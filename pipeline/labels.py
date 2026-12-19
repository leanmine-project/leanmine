#!/usr/bin/env python3
"""Outcome labels for the Carleson cutoff theorems from documentary evidence only.

No similarity score, retrieval index or MetaM check is used. Evidence comes from
  * the Carleson history after the cutoff cf5e2782868a: when each cutoff theorem disappears
    (by fully qualified name, namespace-aware source parsing, moves between files tracked),
    the commit that removed it, and the identifiers that replaced its uses in that commit's diff;
  * the Mathlib history: the Mathlib commit pinned by the removing Carleson commit, whether the
    matched Mathlib declaration was absent at the cutoff Mathlib fb81db9b3272 and present at that
    pin, the Mathlib commit that added it (subject, PR number, author, co-authors).

Classes, per cutoff theorem:
  not_transferred        still in Carleson at HEAD (censored: an upstreamed copy may be pending)
  documented_transfer    removed; a Mathlib declaration matched by full name, final name component,
                         or diff replacement was added to Mathlib after the cutoff and is present
                         at the Mathlib pinned by the removing commit
  already_in_mathlib     removed; the matched Mathlib declaration was already present at the cutoff
  internal_refactor      removed; its uses were replaced by Carleson declarations only
  unresolved             removed; no match, but the removing commit mentions Mathlib or upstreaming
  removed                removed; no match and no Mathlib mention

The parser is validated against the cutoff .olean names (exp3b's 2,199 eligible theorems).
Read-only on both repositories (git plumbing only, no checkout).
"""
import json
import os
import re
import subprocess
import sys
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import DATA, LEANMINE, RESULTS  # noqa: E402

# Defaults are the Carleson benchmark; the LEANMINE_LABEL_* variables run the same procedure on
# another project (PFR: see pfr_benchmark.sh). Field names keep "carleson" for the project keyword.
_E = os.environ.get
CARL = _E("LEANMINE_LABEL_GIT", _E("LEANMINE_CARLESON_GIT", f"{DATA}/philipp_benchmarks/carleson_full"))
MATHLIB = _E("LEANMINE_MATHLIB_GIT", f"{DATA}/philipp_benchmarks/carleson_20250709/.lake/packages/mathlib")
CUTOFF = _E("LEANMINE_LABEL_CUTOFF", "cf5e2782868a")
ML_CUTOFF = _E("LEANMINE_LABEL_ML_CUTOFF", "fb81db9b3272")
SRC_DIR = _E("LEANMINE_LABEL_SRC_DIR", "Carleson")            # source folder of the project
KEYWORD = _E("LEANMINE_LABEL_KEYWORD", "carleson")            # project keyword in Mathlib commit messages
TM_PREFIXES = tuple(_E("LEANMINE_LABEL_TM", "Carleson.ToMathlib").split(","))
TSV = _E("LEANMINE_LABEL_TSV", f"{LEANMINE}/results/exp3c_cutoff_baselines_per_theorem.tsv")
TOOL_JSON = _E("LEANMINE_LABEL_TOOL_JSON", "")                # if set: theorem set from a LeanMine run
OUT = _E("LEANMINE_LABEL_OUT", f"{RESULTS}/carleson_labels")
END = _E("LEANMINE_LABEL_END", "HEAD")                          # end point of the project history
os.makedirs(OUT, exist_ok=True)
GENV = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0")

MATHLIB_MENTION = re.compile(r"mathlib|upstream|ToMathlib|ForMathlib|bump|mathlib4#|already in|merged", re.I)


def git(repo, *args, check=True):
    return subprocess.run(["git", "-C", repo, *args], capture_output=True, text=True, env=GENV,
                          check=check, errors="replace").stdout


class Blobs:
    """`git cat-file --batch` reader with a parse cache keyed by blob id."""

    def __init__(self, repo):
        self.p = subprocess.Popen(["git", "-C", repo, "cat-file", "--batch"], stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE, env=GENV)
        self.cache = {}

    def read(self, oid):
        self.p.stdin.write((oid + "\n").encode())
        self.p.stdin.flush()
        header = self.p.stdout.readline().decode()
        parts = header.split()
        if len(parts) < 3 or parts[1] == "missing":
            return ""
        size = int(parts[2])
        data = self.p.stdout.read(size)
        self.p.stdout.read(1)
        return data.decode("utf-8", errors="replace")

    def decls(self, oid):
        if oid not in self.cache:
            self.cache[oid] = parse_decls(self.read(oid))
        return self.cache[oid]


TOK = re.compile(r'--|/-|-/|"|\n')


def strip_comments(src):
    """Remove line and (nested) block comments and string literals, keeping line breaks."""
    out, i, depth, n = [], 0, 0, len(src)
    while True:
        m = TOK.search(src, i)
        if not m:
            if depth == 0:
                out.append(src[i:])
            break
        t, j = m.group(), m.start()
        if depth == 0:
            out.append(src[i:j])
            if t == "--":
                k = src.find("\n", j)
                i = n if k < 0 else k
            elif t == "/-":
                depth, i = 1, j + 2
            elif t == '"':
                k = j + 1
                while k < n and src[k] != '"':
                    k += 2 if src[k] == "\\" else 1
                out.append(" ")
                i = k + 1
            elif t == "-/":
                i = j + 2
            else:
                out.append("\n")
                i = j + 1
        else:
            if t == "/-":
                depth += 1
                i = j + 2
            elif t == "-/":
                depth -= 1
                i = j + 2
            elif t == "\n":
                out.append("\n")
                i = j + 1
            else:
                i = j + len(t)
    return "".join(out)


IDENT = r"(?:«[^»]+»|[^\s()\[\]{}:,⟨⟩@\"]+)"
PREFIX = r"(?:(?:open|set_option|omit|include|variable)\b[^\n]*?\bin\s+)*"
MODS = r"(?:(?:private|protected|noncomputable|nonrec|scoped|local|public|unsafe|partial)\s+)*"
DECL_RE = re.compile(rf"^\s*{PREFIX}(?:@\[[^\n]*?\]\s*)*{PREFIX}{MODS}(theorem|lemma|def|abbrev|instance|structure|class|inductive|alias|irreducible_def)\s+({IDENT})")
FIELD_RE = re.compile(r"^\s+([^\s:(){}\[\]|,]+)\s*(?=[:({\[])")
NS_RE = re.compile(r"^\s*namespace\s+(\S+)")
SEC_RE = re.compile(r"^\s*(?:noncomputable\s+|public\s+)*section\b\s*(\S*)")
END_RE = re.compile(r"^\s*end\b\s*(\S*)\s*$")


def parse_decls(src):
    """{full_name: (kind, is_private, line_text)}: theorem/lemma/alias and other declarations,
    the `X_def` lemma of `irreducible_def X`, structure/class fields and `extends` projections."""
    out = {}
    stack = []  # (kind, name)
    struct, sstate = None, None  # current structure/class, "header" | "fields"

    def ns_full(name):
        if name.startswith("_root_."):
            return name[len("_root_."):]
        ns = ".".join(x[1] for x in stack if x[0] == "ns")
        return f"{ns}.{name}" if ns else name

    def add_extends(text):
        for part in text.split(","):
            toks = part.strip().split()
            if toks:
                head = toks[0].strip("()").rsplit(".", 1)[-1]
                if head and head[0].isalpha():
                    out.setdefault(f"{struct}.to{head}", ("field", False, part.strip()[:240]))

    for line in strip_comments(src).split("\n"):
        if struct is not None:
            if line.strip() and not line[0].isspace():
                struct, sstate = None, None
            elif sstate == "header":
                seg = line.split("where", 1)[0] if "where" in line else line
                if "extends" in seg:
                    add_extends(seg.split("extends", 1)[1])
                if re.search(r"\bwhere\b", line):
                    sstate = "fields"
                continue
            elif sstate == "fields":
                m = FIELD_RE.match(line)
                if m and m.group(1) not in ("deriving", "mk", "|") and not m.group(1).startswith("--"):
                    nm = m.group(1).strip("«»")
                    if nm.endswith("::"):
                        continue
                    out.setdefault(f"{struct}.{nm}", ("field", False, line.strip()[:240]))
                continue
        m = NS_RE.match(line)
        if m:
            stack.append(("ns", m.group(1)))
            continue
        m = END_RE.match(line)
        if m:
            nm = m.group(1)
            if not stack:
                continue
            if nm:
                for k in range(len(stack) - 1, -1, -1):
                    if stack[k][1] == nm:
                        del stack[k:]
                        break
            else:
                stack.pop()
            continue
        m = SEC_RE.match(line)
        if m and not line.lstrip().startswith("section_"):
            stack.append(("sec", m.group(1)))
            continue
        m = DECL_RE.match(line)
        if m:
            kind, name = m.group(1), m.group(2).strip("«»")
            if kind == "instance" and (name.startswith(":") or name.startswith("[")):
                continue
            full = ns_full(name)
            out[full] = (kind, bool(re.search(r"\bprivate\s", line)), line.strip()[:240])
            if kind == "irreducible_def":
                out[full + "_def"] = ("theorem", False, line.strip()[:240])
            if kind in ("structure", "class"):
                struct = full
                seg = line.split("where", 1)[0]
                if "extends" in seg:
                    add_extends(seg.split("extends", 1)[1])
                sstate = "fields" if re.search(r"\bwhere\b", line) else "header"
    return out


def tree(repo, rev, prefix):
    rows = git(repo, "ls-tree", "-r", rev, "--", prefix).splitlines()
    res = {}
    for r in rows:
        meta, path = r.split("\t", 1)
        if path.endswith(".lean"):
            res[path] = meta.split()[2]
    return res


def names_at(blobs, files, kinds=("theorem", "lemma", "alias", "field")):
    names = {}
    for path, oid in files.items():
        for full, (kind, priv, txt) in blobs.decls(oid).items():
            if kind in kinds or kinds is None:
                names.setdefault(full, (path, kind, priv, txt))
    return names


def blobs_names(blobs, rev, path):
    oid = git(MATHLIB, "rev-parse", f"{rev}:{path}", check=False).strip()
    if not oid or " " in oid:
        return {}
    return {n: v for n, v in blobs.decls(oid).items() if v[0] in ("theorem", "lemma", "alias", "field")}


def mathlib_pin(rev):
    try:
        man = json.loads(git(CARL, "show", f"{rev}:lake-manifest.json"))
    except Exception:
        return None
    for p in man.get("packages", []):
        if p.get("name") == "mathlib":
            return p.get("rev")
    return None


def main():
    carl_blobs = Blobs(CARL)
    ml_blobs = Blobs(MATHLIB)

    # ---- cutoff names, parser validation against the .olean names -------------------------
    import csv
    if TOOL_JSON:
        ref = {r["name"]: {"gt1": 0, "gt2": 0, "in_tm": str(r["mod"].startswith(TM_PREFIXES))}
               for r in json.load(open(TOOL_JSON))["ranked_theorems"]}
    else:
        ref = {r["name"]: r for r in csv.DictReader(open(TSV), delimiter="\t")}
    cut_files = tree(CARL, CUTOFF, SRC_DIR)
    cut_all = {}
    for path, oid in cut_files.items():
        for full, v in carl_blobs.decls(oid).items():
            cut_all.setdefault(full, (path,) + v)
    found = [n for n in ref if n in cut_all]
    validation = {"n_olean_theorems": len(ref), "found_by_parser": len(found),
                  "recall_pct": round(100 * len(found) / len(ref), 2),
                  "missed_sample": sorted(set(ref) - set(cut_all))[:40]}
    print(f"[labels] parser recall on cutoff .olean names: {validation['found_by_parser']}/{len(ref)}", flush=True)

    # ---- walk Carleson history ------------------------------------------------------------
    commits = git(CARL, "rev-list", "--reverse", "--first-parent", f"{CUTOFF}..{END}").split()
    file_names = {p: set(carl_blobs.decls(o)) for p, o in cut_files.items()}
    count = defaultdict(int)
    for s in file_names.values():
        for n in s:
            count[n] += 1
    tracked = set(ref)
    last_vanish = {}
    reappear = defaultdict(int)
    prev = CUTOFF
    for c in commits:
        changed = git(CARL, "diff", "--no-renames", "--name-status", prev, c, "--", SRC_DIR).splitlines()
        before = {n for n in tracked if count[n] > 0}
        for row in changed:
            st, path = row.split("\t", 1)
            if not path.endswith(".lean"):
                continue
            for n in file_names.get(path, set()):
                count[n] -= 1
            if st.startswith("D"):
                file_names.pop(path, None)
                continue
            oid = git(CARL, "rev-parse", f"{c}:{path}").strip()
            s = set(carl_blobs.decls(oid))
            file_names[path] = s
            for n in s:
                count[n] += 1
        after = {n for n in tracked if count[n] > 0}
        for n in before - after:
            last_vanish[n] = c
        for n in after - before:
            if n in last_vanish:
                reappear[n] += 1
                last_vanish.pop(n, None)
        prev = c
    head_present = {n for n in tracked if count[n] > 0}
    print(f"[labels] {len(commits)} commits; cutoff theorems absent at {END}: {len(tracked) - len(head_present)}", flush=True)

    # ---- Mathlib name sets at the cutoff and at every pin used by a removing commit ---------
    ml_sets = {}

    def ml_names(rev):
        if rev not in ml_sets:
            ml_sets[rev] = names_at(ml_blobs, tree(MATHLIB, rev, "Mathlib"))
            print(f"[labels] Mathlib {rev[:10]}: {len(ml_sets[rev])} theorem/lemma/alias names", flush=True)
        return ml_sets[rev]

    ml0 = ml_names(ML_CUTOFF)
    leaf_index = {}

    def leaf_idx(rev):
        if rev not in leaf_index:
            d = defaultdict(list)
            for n in ml_names(rev):
                d[n.rsplit(".", 1)[-1]].append(n)
            leaf_index[rev] = d
        return leaf_index[rev]

    carl_people = set()
    for ln in git(CARL, "log", "--all", "--format=%an%x09%ae").splitlines():
        a, e = (ln.split("\t") + [""])[:2]
        carl_people.add(a.strip().lower())
        carl_people.add(e.strip().lower())

    ml_commit_cache = {}

    def ml_added_commit(name, path, pin):
        key = (name, path, pin)
        if key in ml_commit_cache:
            return ml_commit_cache[key]
        leaf = re.escape(name.rsplit(".", 1)[-1])
        pat = rf"(theorem|lemma|alias)\s+(\S*\.)?{leaf}([^A-Za-z0-9_'.]|$)"
        out = git(MATHLIB, "log", "--reverse", "--format=%H%x1f%ad%x1f%an%x1f%ae%x1f%s%x1f%b%x1e", "--date=short",
                  "-G", pat, f"{ML_CUTOFF}..{pin}", "--", path, check=False)
        rec = None
        for chunk in out.split("\x1e"):
            f = chunk.strip("\n").split("\x1f")
            if len(f) >= 5:
                h, date, an, ae, subj = f[:5]
                body = f[5] if len(f) > 5 else ""
                pr = re.search(r"\(#(\d+)\)\s*$", subj)
                coauth = re.findall(r"Co-authored-by:\s*([^<\n]+)<([^>\n]+)>", body, re.I)
                people = {an.lower(), ae.lower()} | {x.strip().lower() for a, e in coauth for x in (a, e)}
                rec = {"commit": h[:12], "date": date, "author": an, "subject": subj[:200],
                       "pr": int(pr.group(1)) if pr else None,
                       "mentions_carleson": bool(re.search(KEYWORD, subj + body, re.I)),
                       "carleson_contributor": bool(people & carl_people)}
                break
        ml_commit_cache[key] = rec
        return rec

    # ---- classify every cutoff theorem ------------------------------------------------------
    pins = {}
    rows = []
    for n in sorted(tracked):
        r = {"name": n, "leaf": n.rsplit(".", 1)[-1], "gt1": int(ref[n]["gt1"]), "gt2": int(ref[n]["gt2"]),
             "in_tm": ref[n]["in_tm"] in ("1", "True"), "parsed_at_cutoff": n in cut_all,
             "cutoff_stmt": cut_all.get(n, ("", "", False, ""))[3]}
        if n in head_present or n not in cut_all:
            r["class"] = "not_transferred" if n in head_present else "not_parsed"
            rows.append(r)
            continue
        c = last_vanish.get(n)
        if c is None:
            r["class"] = "not_parsed"
            rows.append(r)
            continue
        info = git(CARL, "show", "-s", "--format=%h%x1f%ad%x1f%an%x1f%s%x1f%b", "--date=short", c).split("\x1f")
        r["removal"] = {"commit": info[0], "date": info[1], "author": info[2], "subject": info[3][:200],
                        "mathlib_prs_in_message": sorted(set(int(x) for x in re.findall(r"mathlib4?(?:/pull/|#)(\d{4,6})", info[3] + info[4], re.I)))}
        r["reappeared"] = reappear.get(n, 0)
        pin = pins.get(c) or mathlib_pin(c)
        pins[c] = pin
        r["mathlib_pin"] = pin[:12] if pin else None
        mlp = ml_names(pin) if pin else {}
        # replacement identifiers in the removing commit's diff
        diff = git(CARL, "show", "--format=", "-U0", c, "--", "*.lean")
        repl = set()
        leaf = r["leaf"]
        word = re.compile(rf"(?<![\w.']){re.escape(leaf)}(?![\w'])|{re.escape(n)}")
        for hunk in re.split(r"\n@@[^\n]*@@", diff):
            minus = [l[1:] for l in hunk.split("\n") if l.startswith("-") and not l.startswith("---")]
            plus = [l[1:] for l in hunk.split("\n") if l.startswith("+") and not l.startswith("+++")]
            if not any(word.search(l) for l in minus if not DECL_RE.match(l)):
                continue
            toks_m = set(re.findall(r"[A-Za-z_][\w.'₀-₉ᵢⱼ]*", " ".join(minus)))
            for t in set(re.findall(r"[A-Za-z_][\w.'₀-₉ᵢⱼ]*", " ".join(plus))) - toks_m:
                if "." in t or len(t) > 6:
                    repl.add(t.rstrip("."))
        cands = []
        if n in mlp:
            cands.append((n, "exact_name"))
        for m in leaf_idx(pin).get(leaf, []) if pin else []:
            if m != n:
                cands.append((m, "leaf_name"))
        carl_repl = []
        for t in sorted(repl):
            if t in mlp and t not in [x for x, _ in cands]:
                cands.append((t, "diff_replacement"))
            elif any(t == x or x.endswith("." + t) for x in []):
                pass
        # Carleson-internal replacements (names present in Carleson right after the commit)
        for t in sorted(repl):
            if count.get(t, 0) > 0 or t in cut_all:
                carl_repl.append(t)
        r["diff_replacements_mathlib"] = [x for x, k in cands if k == "diff_replacement"]
        r["diff_replacements_carleson"] = carl_repl[:10]
        ev = []
        for m, how in cands:
            path, kind, priv, txt = mlp[m]
            new = m not in ml0
            e = {"mathlib_name": m, "how": how, "path": path, "stmt": txt, "new_since_cutoff": new}
            if new:
                e["added_by"] = ml_added_commit(m, path, pin)
            ev.append(e)
        r["mathlib_evidence"] = ev
        if any(e["new_since_cutoff"] for e in ev):
            r["class"] = "documented_transfer"
        elif ev:
            r["class"] = "already_in_mathlib"
        elif carl_repl:
            r["class"] = "internal_refactor"
        elif MATHLIB_MENTION.search(info[3] + info[4]):
            r["class"] = "unresolved"
        else:
            r["class"] = "removed"
        rows.append(r)

    # ---- Mathlib-side provenance: commits after the cutoff whose message mentions Carleson ----
    head_pin = mathlib_pin(END)
    log = git(MATHLIB, "log", "--format=%H%x1f%ad%x1f%an%x1f%s%x1e", "--date=short", "-i", "-E", f"--grep={KEYWORD}",
              f"{ML_CUTOFF}..{head_pin}", "--", "Mathlib")
    carl_prs = []
    added_by_carleson_pr = {}
    for chunk in log.split("\x1e"):
        f = chunk.strip("\n").split("\x1f")
        if len(f) < 4:
            continue
        h, date, an, subj = f
        pr = re.search(r"\(#(\d+)\)\s*$", subj)
        added = []
        for row in git(MATHLIB, "diff-tree", "--no-commit-id", "-r", "--name-status", f"{h}^", h, "--", "Mathlib").splitlines():
            st, path = row.split("\t", 1)[0], row.split("\t")[-1]
            if not path.endswith(".lean") or st.startswith("D"):
                continue
            new = blobs_names(ml_blobs, h, path)
            old = blobs_names(ml_blobs, f"{h}^", path) if not st.startswith("A") else {}
            for n in sorted(set(new) - set(old)):
                added.append(n)
                added_by_carleson_pr.setdefault(n, {"pr": int(pr.group(1)) if pr else None, "commit": h[:12], "date": date})
        carl_prs.append({"commit": h[:12], "date": date, "author": an, "subject": subj[:200],
                         "pr": int(pr.group(1)) if pr else None, "added_theorems": added})
    json.dump(carl_prs, open(f"{OUT}/mathlib_commits_mentioning_carleson.json", "w"), indent=1, ensure_ascii=False)
    print(f"[labels] Mathlib commits mentioning Carleson after the cutoff: {len(carl_prs)}, adding {len(added_by_carleson_pr)} theorem names", flush=True)
    for r in rows:
        for e in r.get("mathlib_evidence", []):
            e["in_carleson_mentioning_commit"] = added_by_carleson_pr.get(e["mathlib_name"])
        # same final name component added by a Carleson-mentioning Mathlib commit (any namespace)
        r["carleson_pr_leaf_matches"] = [{"mathlib_name": n, **v} for n, v in added_by_carleson_pr.items()
                                         if n.rsplit(".", 1)[-1] == r["leaf"]][:5]

    from collections import Counter
    cls = Counter(r["class"] for r in rows)
    cross = Counter((r["class"], r["gt1"], r["gt2"]) for r in rows)
    summary = {"validation": validation, "n_commits": len(commits), "classes": dict(cls),
               "class_by_gt1_gt2": {f"{k[0]}|gt1={k[1]}|gt2={k[2]}": v for k, v in sorted(cross.items())},
               "n_distinct_pins": len(set(pins.values()))}
    json.dump(summary, open(f"{OUT}/labels_summary.json", "w"), indent=1)
    with open(f"{OUT}/labels.jsonl", "w") as f:
        for r in rows:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
    print(json.dumps(summary, indent=1), flush=True)


if __name__ == "__main__":
    main()
