#!/usr/bin/env python3
"""Scoreboard of the paper, as used by the pipeline.

For one project: the transfers among the first 50, 100 and 200 theorems, the pull requests among the
first 100, and the AUC, for LeanMine's rankings and the source-based baselines, with a
module-clustered paired bootstrap (1000 resamples, seed 42) for differences.

Rows: the tool's ranked theorems minus compiler-generated names and theorems whose axioms include
sorryAx. Labels: the output of labels.py (class documented_transfer), or a JSON file with a field
transfer per theorem.

Orders (all demote theorems that Stage 3 finds covered first):
  v1, v2      the tool's rankings (fields rank and rank_v2)
  Directory2  (covered, upstreaming-folder tier, source proof lines, name), higher first
  Imports2    (covered, module imports no project module, source proof lines, name), higher first

These are the functions of the paper's scoreboard script that the pipeline calls, unchanged. The
script's commands for the paper's own rounds are left out.
"""
import json
import os
import re
from collections import defaultdict

import numpy as np

# The published source parser (exp3b parse_file_meta), kept as is so the baselines match.
DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped|local|public)\s+)*"
    r"(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)",
    re.MULTILINE,
)
GEN = re.compile(r"\._|\.(?:eq|match|proof)_\d+$|\.(?:eq_def|congr_simp|sizeOf_spec|inj|injEq)$")
UPSTREAM_RE = re.compile(  # exp3c_cutoff_baselines.UPSTREAM_RE
    r"\bTODO\b.*\b(PR|move|to)\b.*\b(to)?mathlib\b"
    r"|^--\s*(move\s+)?to\s+mathlib\."
    r"|\bwant to upstream\b",
    re.IGNORECASE,
)


def load_labels(path):
    """name -> (y, prs)."""
    out = {}
    if path.endswith(".json"):
        for nm, r in json.load(open(path)).items():
            out[nm] = (int(r.get("transfer", 0)), [r["pr"]] if r.get("pr") else [])
        return out
    for ln in open(path):
        r = json.loads(ln)
        new = [e for e in r.get("mathlib_evidence", []) if e.get("new_since_cutoff")]
        prs = sorted({e["added_by"]["pr"] for e in new if e.get("added_by") and e["added_by"].get("pr")})
        out[r["name"]] = (int(r.get("class") == "documented_transfer"), prs)
    return out


_meta_cache = {}
_comment_cache = {}


def comment_flag(src_root, mod, name):
    """pfr_benchmark.comment_flags: an upstreaming comment flags the next one (or two, if it says
    "both") declarations."""
    if mod not in _comment_cache:
        fp = os.path.join(src_root, *mod.split(".")) + ".lean"
        flagged = set()
        if os.path.exists(fp):
            s = open(fp, encoding="utf-8", errors="ignore").read()
            decls = [(s.count("\n", 0, m.start()), m.group(2)) for m in DECL_RE.finditer(s)]
            for ln, line in enumerate(s.splitlines()):
                t = line.strip()
                if not t.startswith("--") or not UPSTREAM_RE.search(t):
                    continue
                k = 2 if re.search(r"\bboth\b", t, re.IGNORECASE) else 1
                for _, nm in [d for d in decls if d[0] > ln][:k]:
                    flagged.add(nm.rsplit(".", 1)[-1])
        _comment_cache[mod] = flagged
    return name.rsplit(".", 1)[-1] in _comment_cache[mod]


def proof_lines(src_root, mod, name):
    if mod not in _meta_cache:
        fp = os.path.join(src_root, *mod.split(".")) + ".lean"
        info = {}
        if os.path.exists(fp):
            s = open(fp, encoding="utf-8", errors="ignore").read()
            ms = list(DECL_RE.finditer(s))
            for i, m in enumerate(ms):
                end = ms[i + 1].start() if i + 1 < len(ms) else len(s)
                chunk = s[m.start():end]
                cut = re.search(r"\n(?:@\[|(?:private|protected|noncomputable|scoped|local)\s+)?"
                                r"(?:def|abbrev|structure|class|inductive|instance|section|namespace|end\b|/--)", chunk[1:])
                if cut:
                    chunk = chunk[:cut.start() + 1]
                b = chunk.find(":=")
                pr = chunk[b + 2:] if b != -1 else chunk
                n = max(1, len([l for l in pr.splitlines() if l.strip() and not l.strip().startswith("--")]))
                info[m.group(2)] = n
                info[m.group(2).rsplit(".", 1)[-1]] = n
        _meta_cache[mod] = info
    info = _meta_cache[mod]
    return info.get(name) or info.get(name.rsplit(".", 1)[-1]) or 1


def rows_of(tool_json):
    out = []
    for r in json.load(open(tool_json))["ranked_theorems"]:
        if GEN.search(r["name"]) or r["name"].startswith("_private."):
            continue
        if any("sorryAx" in a for a in r.get("non_std_axioms", [])):
            continue
        out.append(r)
    return out


def roc_auc(scores, y):
    y = np.asarray(y)
    s = np.asarray(scores, dtype=float)
    pos, neg = s[y == 1], s[y == 0]
    if len(pos) == 0 or len(neg) == 0:
        return float("nan")
    order = np.argsort(np.concatenate([pos, neg]), kind="mergesort")
    ranks = np.empty(len(order))
    allv = np.concatenate([pos, neg])[order]
    # average ranks for ties
    i = 0
    r = np.arange(1, len(allv) + 1, dtype=float)
    while i < len(allv):
        j = i
        while j + 1 < len(allv) and allv[j + 1] == allv[i]:
            j += 1
        r[i:j + 1] = (i + j + 2) / 2.0
        i = j + 1
    ranks[order] = r
    return float((ranks[:len(pos)].sum() - len(pos) * (len(pos) + 1) / 2) / (len(pos) * len(neg)))


def build(tool_json, cfg):
    labels = load_labels(cfg["labels"])
    feat = []
    for r in rows_of(tool_json):
        y, prs = labels.get(r["name"], (0, []))
        feat.append(dict(
            name=r["name"], mod=r["mod"], y=y, prs=prs,
            covered=bool(r["metam_exact"] or r["metam_covers"]), glue=bool(r["is_glue"]),
            covered2=bool(r["metam_exact"] or r["metam_covers"]
                          or any(c.rsplit("|", 1)[-1] == "ok" for c in r.get("v2_cover", []))),
            rel_kinds=sorted({x.split("|")[1] for x in r.get("relations", [])}),
            missing_inst=bool(r.get("missing_inst")), canon_equal=bool(r.get("canon_equal")),
            rank_v1=r["rank"], rank_v2=r.get("rank_v2", 0), z=r.get("v2_z", []),
            standalone=bool(r.get("standalone")), in_tm=r["mod"].startswith(cfg["tm"]),
            pl=proof_lines(cfg["src"], r["mod"], r["name"]), rel=r.get("relations", []),
            comment=comment_flag(cfg["src"], r["mod"], r["name"]), in_deg=r.get("in_deg", 0),
        ))
    return feat


def orders(feat, weights=None):
    N = len(feat)
    idx = range(N)
    cov = lambda f: 0 if f["covered"] else 1  # noqa: E731
    cov2 = lambda f: 0 if f["covered2"] else 1  # noqa: E731
    tier = lambda f: 2 if f["in_tm"] and f["standalone"] else (1 if f["in_tm"] else 0)  # noqa: E731
    o = {
        "v1": sorted(idx, key=lambda i: feat[i]["rank_v1"]),
        "v2": sorted(idx, key=lambda i: feat[i]["rank_v2"]),
        "Directory": sorted(idx, key=lambda i: (cov(feat[i]), 2 if feat[i]["in_tm"] and feat[i]["standalone"]
                                                else (1 if feat[i]["in_tm"] else 0), feat[i]["pl"], feat[i]["name"]),
                            reverse=True),
        "Imports": sorted(idx, key=lambda i: (cov(feat[i]), int(feat[i]["standalone"]), feat[i]["pl"], feat[i]["name"]),
                          reverse=True),
        # the baselines with v2's coverage, so a comparison with v2 isolates the ranking
        "Directory2": sorted(idx, key=lambda i: (cov2(feat[i]), tier(feat[i]), feat[i]["pl"], feat[i]["name"]),
                             reverse=True),
        "Imports2": sorted(idx, key=lambda i: (cov2(feat[i]), int(feat[i]["standalone"]), feat[i]["pl"],
                                               feat[i]["name"]), reverse=True),
        "Comments2": sorted(idx, key=lambda i: (cov2(feat[i]), int(feat[i]["comment"]), feat[i]["pl"],
                                                feat[i]["name"]), reverse=True),
        "Dir+Comments2": sorted(idx, key=lambda i: (cov2(feat[i]), 2 if feat[i]["comment"] else tier(feat[i]),
                                                    feat[i]["pl"], feat[i]["name"]), reverse=True),
        "ProofLines": sorted(idx, key=lambda i: (feat[i]["pl"], feat[i]["name"]), reverse=True),
        "Callers": sorted(idx, key=lambda i: (feat[i]["in_deg"], feat[i]["name"]), reverse=True),
    }
    if weights is not None:
        o["v2*"] = score_order(feat, weights)
        w0 = list(weights)
        w0[0] = 0.0
        o["v2*-nomod"] = score_order(feat, w0)
    return o


def score_order(feat, w):
    def key(i):
        f = feat[i]
        s = sum(a * b for a, b in zip(w, f["z"]))
        return (0 if f["covered2"] else 1, 0 if f["glue"] else 1, s, f["name"])
    return sorted(range(len(feat)), key=key, reverse=True)


def metrics(order, feat):
    y = [f["y"] for f in feat]
    N = len(feat)
    sc = np.zeros(N)
    for r, i in enumerate(order):
        sc[i] = N - r
    top = lambda k: sum(feat[i]["y"] for i in order[:k])  # noqa: E731
    prs = {p for i in order[:100] if feat[i]["y"] for p in feat[i]["prs"]}
    return dict(at50=top(50), at100=top(100), at200=top(200), prs100=len(prs), auc=round(roc_auc(sc, y), 3))


def boot(order_a, order_b, feat, n_boot=1000, seed=42):
    rng = np.random.default_rng(seed)
    by = defaultdict(list)
    for i, f in enumerate(feat):
        by[f["mod"]].append(i)
    um = sorted(by)
    ra = {i: r for r, i in enumerate(order_a)}
    rb = {i: r for r, i in enumerate(order_b)}
    N = len(feat)
    sa = np.array([N - ra[i] for i in range(N)], dtype=float)
    sb = np.array([N - rb[i] for i in range(N)], dtype=float)
    d100, dauc = [], []
    for _ in range(n_boot):
        idx = [i for m in rng.choice(um, size=len(um), replace=True) for i in by[m]]
        yy = [feat[i]["y"] for i in idx]
        tot = sum(yy)
        if tot == 0 or tot == len(yy):
            continue
        oa = sorted(idx, key=lambda i: ra[i])
        ob = sorted(idx, key=lambda i: rb[i])
        d100.append(sum(feat[i]["y"] for i in oa[:100]) - sum(feat[i]["y"] for i in ob[:100]))
        dauc.append(roc_auc(sa[idx], yy) - roc_auc(sb[idx], yy))
    q = lambda d: [round(float(np.percentile(d, 2.5)), 3), round(float(np.percentile(d, 97.5)), 3)]  # noqa: E731
    return dict(d100=q(d100), dauc=q(dauc))
