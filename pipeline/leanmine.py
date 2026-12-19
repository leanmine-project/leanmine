#!/usr/bin/env python3
"""LeanMine pipeline: fetch and build a Lean project at a cutoff, rank its theorems with LeanMine,
label which theorems later moved to Mathlib, and score the ranking against simple baselines.

  python3 pipeline/leanmine.py list                     benchmark projects of the paper
  python3 pipeline/leanmine.py fetch  <project>         clone, check out the cutoff, build it
  python3 pipeline/leanmine.py tool   <toolchain>       build LeanMine for a Lean toolchain
  python3 pipeline/leanmine.py run    <project>         rank the cutoff's theorems
  python3 pipeline/leanmine.py run    --project-dir DIR rank any built Lake project
  python3 pipeline/leanmine.py labels <project>         transfers to Mathlib after the cutoff
  python3 pipeline/leanmine.py score  <project> [...]   AUC and transfers in the first 100
  python3 pipeline/leanmine.py all    <project>         fetch, run, labels, score

Settings (environment variables):
  LEANMINE_WORK         clones, builds and tool builds        (default: <repo>/work)
  LEANMINE_OUT          rankings, labels and scores           (default: <repo>/out)
  ELAN_HOME             elan installation                     (default: ~/.elan)
  LEANMINE_MATHLIB_GIT  full clone of mathlib4, for labels    (default: <work>/mathlib4, cloned on demand)
  LEANMINE_THREADS      worker threads                        (default: number of CPUs)

The ranking flags are those of the paper's frozen v3 tool. One run writes three rankings into the
JSON report: rank (v1), rank_v2 and rank_v3. The labels are computed by the procedure of the paper
(pipeline/labels.py) and the scores by its scoreboard (pipeline/scoreboard.py).
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from collections import defaultdict

sys.dont_write_bytecode = True  # imports from compat/ and pipeline/ leave no __pycache__
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "compat"))
import make_compat as mc  # noqa: E402  (FILES, RENAMES, version, is_old)

_E = os.environ.get
WORK = os.path.abspath(os.path.expanduser(_E("LEANMINE_WORK", os.path.join(ROOT, "work"))))
OUT = os.path.abspath(os.path.expanduser(_E("LEANMINE_OUT", os.path.join(ROOT, "out"))))
ELAN = os.path.abspath(os.path.expanduser(_E("ELAN_HOME", "~/.elan")))
MATHLIB_GIT = os.path.abspath(os.path.expanduser(_E("LEANMINE_MATHLIB_GIT", os.path.join(WORK, "mathlib4"))))
THREADS = int(_E("LEANMINE_THREADS", str(os.cpu_count() or 1)))
FLAGS = ["--metam-all", "--v2-struct", "--exact-top", "300"]  # the paper's frozen v3 tool
PROJECTS = json.load(open(os.path.join(ROOT, "pipeline", "projects.json")))
MIN_TRANSFERS = 15  # inclusion rule of the held-out rounds

# From Lean v4.34 on, every import turns initializer execution off and
# importModules (loadExts := true) then fails; the build re-enables it before each such import.
INIT_RE = re.compile(r"^(\s*)((?:let env ← )?Lean\.importModules \w+ \{\} \(trustLevel := 1024\) \(loadExts := true\))\s*$",
                     re.M)


def say(msg):
    print(msg, flush=True)


def elan_env(**extra):
    env = dict(os.environ, ELAN_HOME=ELAN, PATH=f"{ELAN}/bin:" + _E("PATH", ""), PYTHONDONTWRITEBYTECODE="1")
    env.update(extra)
    return env


def sh(cmd, cwd=None, env=None, log=None, timeout=None, check=False):
    t = time.time()
    p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)
    if log:
        with open(log, "a") as fh:
            fh.write(f"$ {' '.join(cmd)}  [{time.time() - t:.0f}s, exit {p.returncode}]\n"
                     f"{p.stdout[-20000:]}\n{p.stderr[-20000:]}\n")
    if check and p.returncode != 0:
        sys.exit(f"failed ({p.returncode}): {' '.join(cmd)}\n{(p.stdout + p.stderr)[-3000:]}")
    return p


def git(repo, *args):
    return subprocess.run(["git", "-C", repo, *args], capture_output=True, text=True, check=True,
                          env=dict(os.environ, GIT_OPTIONAL_LOCKS="0")).stdout.strip()


def short_tc(tc):
    return tc.strip().split(":")[-1]


def sysroot(tc):
    """The toolchain's prefix; installs the toolchain with elan if needed."""
    env = elan_env()
    sh([f"{ELAN}/bin/elan", "toolchain", "install", f"leanprover/lean4:{tc}"], env=env)
    p = sh([f"{ELAN}/bin/elan", "run", f"leanprover/lean4:{tc}", "lean", "--print-prefix"], env=env, check=True)
    return p.stdout.strip()


# ---------------------------------------------------------------- tool builds

def tool_files(tc):
    """{relative path: content} of the tool source as built for toolchain tc."""
    out = {}
    for f in mc.FILES:
        p = os.path.join(ROOT, f)
        paths = [p] if os.path.isfile(p) else sorted(
            os.path.join(r, n) for r, _, ns in os.walk(p) for n in ns if n.endswith(".lean"))
        for q in paths:
            s = open(q, encoding="utf-8").read()
            out[os.path.relpath(q, ROOT)] = patch_source(s, tc) if q.endswith(".lean") else s
    out["lean-toolchain"] = f"leanprover/lean4:{tc}\n"
    return out


def patch_source(src, tc):
    """compat/make_compat.py renames for toolchains before v4.35; the
    initializer line for toolchains from v4.34 on. Neither changes what the tool computes."""
    v = mc.version(tc)
    if v < (4, 35, 0):
        rules = list(mc.RENAMES)
        if mc.is_old(tc):
            rules += mc.OLD_RENAMES + (mc.VERY_OLD_RENAMES if v < (4, 14, 0) else [])
        for pat, rep in rules:
            src = re.sub(pat, rep, src)
    if v >= (4, 34, 0):
        src = INIT_RE.sub(lambda m: f"{m.group(1)}unsafe Lean.enableInitializersExecution\n{m.group(1)}{m.group(2)}", src)
    return src


def tool(tc):
    """Path of the leanmine executable for toolchain tc, built once per source version."""
    tc = short_tc(tc)
    dst = os.path.join(WORK, "tool", tc)
    exe = os.path.join(dst, ".lake", "build", "bin", "leanmine")
    stamp = os.path.join(dst, "SOURCE_SHA256")
    files = tool_files(tc)
    digest = hashlib.sha256(json.dumps(files, sort_keys=True).encode()).hexdigest()
    if os.path.exists(exe) and os.path.exists(stamp) and open(stamp).read() == digest:
        return exe
    for rel, content in files.items():
        q = os.path.join(dst, rel)
        os.makedirs(os.path.dirname(q), exist_ok=True)
        if not os.path.exists(q) or open(q, encoding="utf-8").read() != content:
            open(q, "w", encoding="utf-8").write(content)
    sysroot(tc)  # installs the toolchain
    say(f"[tool {tc}] building LeanMine in {dst}")
    p = sh(["lake", "build", "leanmine"], cwd=dst, env=elan_env(), log=os.path.join(dst, "build.log"))
    if p.returncode != 0 or not os.path.exists(exe):
        sys.exit(f"[tool {tc}] build failed; see {dst}/build.log")
    open(stamp, "w").write(digest)
    return exe


# ---------------------------------------------------------------- projects

def spec(name):
    if name not in PROJECTS:
        sys.exit(f"unknown project {name!r}; see `leanmine.py list`, or use --repo for another project")
    return dict(PROJECTS[name], name=name)


def pdir(name):
    return os.path.join(WORK, "projects", name)


def odir(name):
    d = os.path.join(OUT, name)
    os.makedirs(d, exist_ok=True)
    return d


def load_meta(name):
    f = os.path.join(OUT, name, "meta.json")
    if not os.path.exists(f):
        sys.exit(f"[{name}] no {f}: run `leanmine.py fetch {name}` first")
    return json.load(open(f))


def save_meta(name, meta):
    json.dump(meta, open(os.path.join(odir(name), "meta.json"), "w"), indent=1)


def fetch(name, args):
    sp = spec(name) if name in PROJECTS else dict(name=name, repo=args.repo, src_dir=args.src_dir,
                                                   upstream_folders=[t for t in (args.folders or "").split(",") if t],
                                                   keyword=args.keyword or re.escape(args.repo), group="user")
    if not sp.get("repo"):
        sys.exit("a project outside the benchmark needs --repo OWNER/NAME (and --src-dir, --keyword)")
    full, cut = os.path.join(pdir(name), "full"), os.path.join(pdir(name), "cutoff")
    log = os.path.join(odir(name), "fetch.log")
    os.makedirs(pdir(name), exist_ok=True)
    if not os.path.isdir(full):
        say(f"[{name}] cloning {sp['repo']}")
        sh(["git", "clone", "-q", f"https://github.com/{sp['repo']}.git", full], log=log, check=True)
    head = git(full, "rev-parse", "HEAD")
    if args.cutoff_date:  # the date rule of the held-out rounds: last first-parent commit before the date
        cutoff = git(full, "rev-list", "-1", "--first-parent", f"--before={args.cutoff_date}", head)
        end = git(full, "rev-list", "-1", "--first-parent", f"--before={args.end_date}", head) if args.end_date else head
    else:
        cutoff, end = sp.get("cutoff", head), sp.get("end", head)
    for c in (cutoff, end):
        if subprocess.run(["git", "-C", full, "cat-file", "-e", f"{c}^{{commit}}"]).returncode != 0:
            sys.exit(f"[{name}] commit {c} is not in the clone (history rewritten upstream?)")
    tc = short_tc(git(full, "show", f"{cutoff}:lean-toolchain"))
    man = json.loads(git(full, "show", f"{cutoff}:lake-manifest.json"))
    ml = [p["rev"] for p in man["packages"] if p["name"] == "mathlib"]
    meta = dict(sp, cutoff=cutoff, end=end, toolchain=tc, mathlib_rev=ml[0] if ml else None,
                cutoff_date=git(full, "show", "-s", "--format=%cI", cutoff),
                end_date=git(full, "show", "-s", "--format=%cI", end))
    say(f"[{name}] cutoff {cutoff[:12]} ({meta['cutoff_date'][:10]}), end {end[:12]} ({meta['end_date'][:10]}), "
        f"Lean {tc}, Mathlib {(meta['mathlib_rev'] or '-')[:12]}")
    if not os.path.isdir(cut):
        sh(["git", "-C", full, "worktree", "add", "--detach", cut, cutoff], log=log, check=True)
    if args.no_build:
        meta["status"] = "source"
        save_meta(name, meta)
        return meta
    sysroot(tc)
    env = elan_env()
    t = time.time()
    say(f"[{name}] lake exe cache get; lake build (this can take an hour)")
    meta["cache_get_exit"] = sh(["lake", "exe", "cache", "get"], cwd=cut, env=env, log=log).returncode
    p = sh(["lake", "build"], cwd=cut, env=env, log=log)
    meta.update(build_exit=p.returncode, build_sec=round(time.time() - t),
                status="built" if p.returncode == 0 else "build_failed")
    save_meta(name, meta)
    say(f"[{name}] {meta['status']} in {meta['build_sec']} s" + ("" if p.returncode == 0 else f"; see {log}"))
    return meta


def olean_root(proj):
    for d in (f"{proj}/.lake/build/lib/lean", f"{proj}/.lake/build/lib"):
        if os.path.isdir(d):
            return d
    sys.exit(f"no build in {proj}/.lake/build: build the project first (lake build)")


def search_path(proj, root):
    sub = os.path.relpath(root, f"{proj}/.lake/build")
    pk = f"{proj}/.lake/packages"
    sp = [root] + [f"{pk}/{p}/.lake/build/{sub}" for p in (sorted(os.listdir(pk)) if os.path.isdir(pk) else [])
                   if os.path.isdir(f"{pk}/{p}/.lake/build/{sub}")]
    return sp, f"{pk}/mathlib/.lake/build/{sub}"


def run(name, proj, top, extra=()):
    tc = short_tc(open(os.path.join(proj, "lean-toolchain")).read())
    exe = tool(tc)
    root = olean_root(proj)
    sp, ml = search_path(proj, root)
    out = odir(name)
    env = dict(os.environ, LEAN_SYSROOT=sysroot(tc))
    cmd = [exe, "--proj-olean", root, "--search-path", ":".join(sp), "--out", f"{out}/leanmine.json",
           "--threads", str(THREADS), "--top", str(top)]
    cmd += (["--mathlib-olean", ml] if os.path.isdir(ml) else []) + FLAGS + list(extra)
    say(f"[{name}] LeanMine on {root} (Lean {tc}); log {out}/leanmine.log")
    t = time.time()
    with open(f"{out}/leanmine.log", "w") as lg:
        p = subprocess.run(cmd, cwd=out, env=env, stdout=lg, stderr=subprocess.STDOUT)
    for ln in open(f"{out}/leanmine.log"):
        if ln.startswith(("[Stage 0", "[Stage 1]", "[Stage 3] Live", "[Stage 3b", "[LeanMine] Complete")):
            say(f"[{name}] {ln.rstrip()[:200]}")
    if p.returncode != 0:
        sys.exit(f"[{name}] LeanMine exit {p.returncode}; see {out}/leanmine.log")
    write_ranking(f"{out}/leanmine.json", f"{out}/ranking.tsv")
    say(f"[{name}] ranking ({time.time() - t:.0f} s): {out}/ranking.tsv")


def write_ranking(js, tsv):
    rows = json.load(open(js))["ranked_theorems"]
    rows.sort(key=lambda r: r.get("rank_v3", r["rank"]))
    cols = ["rank_v3", "rank_v2", "rank", "name", "mod", "upstream_folder", "standalone", "n_sig_np", "n_val_np",
            "name_sibling", "best_mathlib_cos", "proof_nodes", "is_glue"]
    with open(tsv, "w") as fh:
        fh.write("\t".join(["rank_v3", "rank_v2", "rank_v1", "name", "module", "upstream_folder", "standalone",
                            "n_sig_np", "n_val_np", "name_sibling", "mathlib_cos", "proof_nodes", "glue",
                            "covered"]) + "\n")
        for r in rows:
            cov = bool(r.get("metam_exact") or r.get("metam_covers")
                       or any(c.rsplit("|", 1)[-1] == "ok" for c in r.get("v2_cover", [])))
            fh.write("\t".join(str(r.get(c, "")) for c in cols) + f"\t{cov}\n")


# ---------------------------------------------------------------- labels

def mathlib_clone():
    if not os.path.isdir(os.path.join(MATHLIB_GIT, ".git")) and not os.path.isfile(os.path.join(MATHLIB_GIT, "HEAD")):
        say(f"[labels] cloning mathlib4 into {MATHLIB_GIT} (full history, about 0.6 GB)")
        os.makedirs(os.path.dirname(MATHLIB_GIT), exist_ok=True)
        sh(["git", "clone", "-q", "https://github.com/leanprover-community/mathlib4.git", MATHLIB_GIT], check=True)
    return MATHLIB_GIT


def labels(name):
    meta = load_meta(name)
    cut, full = os.path.join(pdir(name), "cutoff"), os.path.join(pdir(name), "full")
    out = odir(name)
    exe = tool(meta["toolchain"])
    st0 = f"{out}/stage0.json"
    if not os.path.exists(st0):
        env = dict(os.environ, LEAN_SYSROOT=sysroot(meta["toolchain"]))
        with open(f"{out}/stage0.log", "w") as lg:
            p = subprocess.run([exe, "--proj-olean", olean_root(cut), "--skip-stage2", "--threads", str(THREADS),
                                "--top", "0", "--out", st0], cwd=out, env=env, stdout=lg, stderr=subprocess.STDOUT)
        if p.returncode != 0:
            sys.exit(f"[{name}] Stage 0 failed; see {out}/stage0.log")
    ml = mathlib_clone()
    if subprocess.run(["git", "-C", ml, "cat-file", "-e", f"{meta['mathlib_rev']}^{{commit}}"]).returncode != 0:
        sh(["git", "-C", ml, "fetch", "-q", "origin"], check=True)
    lab = f"{out}/labels"
    os.makedirs(lab, exist_ok=True)
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", LEANMINE_ROOT=ROOT, LEANMINE_RESULTS=out,
               LEANMINE_LABEL_GIT=full, LEANMINE_LABEL_CUTOFF=meta["cutoff"], LEANMINE_LABEL_END=meta["end"],
               LEANMINE_LABEL_ML_CUTOFF=meta["mathlib_rev"], LEANMINE_MATHLIB_GIT=ml,
               LEANMINE_LABEL_SRC_DIR=meta["src_dir"], LEANMINE_LABEL_KEYWORD=meta["keyword"],
               LEANMINE_LABEL_TM=",".join(meta["upstream_folders"]) or "__no_upstreaming_folder__",
               LEANMINE_LABEL_TOOL_JSON=st0, LEANMINE_LABEL_OUT=lab, GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0")
    say(f"[{name}] labels from {meta['cutoff'][:12]} to {meta['end'][:12]} (git history of the project and Mathlib)")
    with open(f"{out}/labels.log", "w") as lg:
        p = subprocess.run([sys.executable, "-I", "-B", os.path.join(ROOT, "pipeline", "labels.py")],
                           env=env, stdout=lg, stderr=subprocess.STDOUT)
    if p.returncode != 0:
        sys.exit(f"[{name}] label procedure failed; see {out}/labels.log")
    summ = json.load(open(f"{lab}/labels_summary.json"))
    n_tr = summ["classes"].get("documented_transfer", 0)
    meta.update(n_theorems=json.load(open(st0))["n_theorems"], n_documented_transfers=n_tr,
                included=n_tr >= MIN_TRANSFERS)
    save_meta(name, meta)
    say(f"[{name}] {meta['n_theorems']} theorems, {n_tr} documented transfers {dict(summ['classes'])}")


# ---------------------------------------------------------------- scores

METHODS = ("v3", "v2", "v1", "Imports2", "Directory2")
PAIRS = (("v3", "Imports2"), ("v3", "Directory2"), ("v3", "v2"))


def feats(name, tool_json, labels_jsonl, src, folders):
    sys.path.insert(0, os.path.join(ROOT, "pipeline"))
    import scoreboard as sb  # noqa: E402
    cfg = dict(src=src, tm=tuple(folders) or ("\0",), labels=labels_jsonl)
    feat = sb.build(tool_json, cfg)
    raw = {r["name"]: r for r in json.load(open(tool_json))["ranked_theorems"]}
    for f in feat:
        f["rank_v3"] = raw[f["name"]]["rank_v3"]
    o = sb.orders(feat)
    o["v3"] = sorted(range(len(feat)), key=lambda i: feat[i]["rank_v3"])
    return sb, feat, o


def score(names):
    import numpy as np
    data, res = [], {"projects": names, "per_project": {}, "pooled": {}}
    for n in names:
        meta = load_meta(n)
        tj, lj = f"{OUT}/{n}/leanmine.json", f"{OUT}/{n}/labels/labels.jsonl"
        folders = meta["upstream_folders"]
        for f in (tj, lj):
            if not os.path.exists(f):
                sys.exit(f"[{n}] missing {f}")
        sb, feat, o = feats(n, tj, lj, os.path.join(pdir(n), "cutoff"), folders)
        has_tm = bool(folders)
        data.append((n, feat, o, has_tm))
        say(f"\n== {n}: {len(feat)} theorems, {sum(f['y'] for f in feat)} transfers, "
            f"upstreaming folder: {', '.join(folders) or 'none'}")
        pp = {}
        for k in METHODS:
            if k.startswith("Dir") and not has_tm:
                continue
            m = sb.metrics(o[k], feat)
            pp[k] = m
            say(f"  {k:11s} @50 {m['at50']:3d}  @100 {m['at100']:3d}  @200 {m['at200']:3d}  AUC {m['auc']:.3f}")
        for a, b in PAIRS:
            if b.startswith("Dir") and not has_tm:
                continue
            bt = sb.boot(o[a], o[b], feat)
            pp[f"{a} - {b}"] = bt
            say(f"  {a} - {b}: difference @100, 95% interval {bt['d100']}; AUC {bt['dauc']}")
        res["per_project"][n] = pp
    if len(data) > 1:  # pooled over the projects
        say("\n== pooled")
        for k in METHODS:
            dd = [(f, o) for _, f, o, has_tm in data if has_tm or not k.startswith("Dir")]
            pk = {m: sum(sb.metrics(o[k], f)[m] for f, o in dd) for m in ("at50", "at100", "at200")}
            pk.update(auc_mean=round(float(np.mean([sb.metrics(o[k], f)["auc"] for f, o in dd])), 3),
                      n_projects=len(dd))
            res["pooled"][k] = pk
            say(f"  {k:11s} @100 {pk['at100']:4d}  mean AUC {pk['auc_mean']:.3f}  ({len(dd)} projects)")
        for a, b in PAIRS:
            rng = np.random.default_rng(42)
            pre = []
            for _, f, o, has_tm in data:
                if b.startswith("Dir") and not has_tm:
                    continue
                by = defaultdict(list)
                for i, x in enumerate(f):
                    by[x["mod"]].append(i)
                N = len(f)
                ra = {i: r for r, i in enumerate(o[a])}
                rb = {i: r for r, i in enumerate(o[b])}
                pre.append((f, sorted(by), by, ra, rb, np.array([N - ra[i] for i in range(N)], float),
                            np.array([N - rb[i] for i in range(N)], float)))
            d100, dauc = [], []
            for _ in range(1000):
                s100, sauc = 0, []
                for f, um, by, ra, rb, sa, sbb in pre:
                    idx = [i for m in rng.choice(um, size=len(um), replace=True) for i in by[m]]
                    yy = [f[i]["y"] for i in idx]
                    if 0 < sum(yy) < len(yy):
                        oa = sorted(idx, key=lambda i: ra[i])
                        ob = sorted(idx, key=lambda i: rb[i])
                        s100 += sum(f[i]["y"] for i in oa[:100]) - sum(f[i]["y"] for i in ob[:100])
                        sauc.append(sb.roc_auc(sa[idx], yy) - sb.roc_auc(sbb[idx], yy))
                d100.append(s100)
                dauc.append(float(np.mean(sauc)) if sauc else 0.0)
            q = lambda d: [round(float(np.percentile(d, 2.5)), 3), round(float(np.percentile(d, 97.5)), 3)]  # noqa: E731
            res["pooled"][f"{a} - {b}"] = {"d100": q(d100), "dauc_mean": q(dauc), "n_projects": len(pre)}
            say(f"  {a} - {b} ({len(pre)} projects): difference @100 {q(d100)}, mean AUC {q(dauc)}")
    path = os.path.join(OUT, "score_" + ("_".join(names) if len(names) <= 3 else f"{len(names)}_projects") + ".json")
    os.makedirs(OUT, exist_ok=True)
    json.dump(res, open(path, "w"), indent=1)
    say(f"\nscores: {path}")


# ---------------------------------------------------------------- command line

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("list", help="benchmark projects")
    f = sub.add_parser("fetch", help="clone a project, check out its cutoff and build it")
    f.add_argument("project")
    f.add_argument("--repo", help="GitHub OWNER/NAME, for a project outside the benchmark")
    f.add_argument("--src-dir", help="the project's source folder (its root module name)")
    f.add_argument("--folders", help="upstreaming folders as module prefixes, comma-separated")
    f.add_argument("--keyword", help="regular expression naming the project in Mathlib commit messages")
    f.add_argument("--cutoff-date", help="cutoff by date (ISO 8601) instead of the pinned commit")
    f.add_argument("--end-date", help="end point by date (default: HEAD)")
    f.add_argument("--no-build", action="store_true", help="check out the source only, without building it")
    t = sub.add_parser("tool", help="build LeanMine for a Lean toolchain")
    t.add_argument("toolchain", help="for example v4.22.0-rc2")
    r = sub.add_parser("run", help="rank the theorems of a built project")
    r.add_argument("project", nargs="?")
    r.add_argument("--project-dir", help="any built Lake project (default: the fetched cutoff)")
    r.add_argument("--top", type=int, default=25, help="theorems to print per ranking (default 25)")
    lb = sub.add_parser("labels", help="label the transfers to Mathlib between the cutoff and the end point")
    lb.add_argument("project")
    s = sub.add_parser("score", help="score the rankings against the labels")
    s.add_argument("projects", nargs="+")
    a = sub.add_parser("all", help="fetch, run, labels, score")
    a.add_argument("project")
    args = ap.parse_args()

    if args.cmd == "list":
        say(f"{'project':46s} {'group':11s} {'Lean':13s} {'transfers':>9s}  repository")
        for n, p in PROJECTS.items():
            say(f"{n:46s} {p['group']:11s} {p['toolchain']:13s} {str(p.get('n_transfers') or ''):>9s}  {p['repo']}")
    elif args.cmd == "fetch":
        fetch(args.project, args)
    elif args.cmd == "tool":
        say(tool(args.toolchain))
    elif args.cmd == "run":
        if args.project_dir:
            proj = os.path.abspath(args.project_dir)
            run(args.project or os.path.basename(proj.rstrip("/")), proj, args.top)
        else:
            run(args.project, os.path.join(pdir(args.project), "cutoff"), args.top)
    elif args.cmd == "labels":
        labels(args.project)
    elif args.cmd == "score":
        score(args.projects)
    elif args.cmd == "all":
        ns = argparse.Namespace(repo=None, src_dir=None, folders=None, keyword=None, cutoff_date=None, end_date=None,
                                no_build=False)
        meta = fetch(args.project, ns)
        if meta.get("status") != "built":
            sys.exit(f"[{args.project}] build failed")
        run(args.project, os.path.join(pdir(args.project), "cutoff"), 25)
        labels(args.project)
        score([args.project])


if __name__ == "__main__":
    main()
