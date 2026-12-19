#!/usr/bin/env python3
"""Build LeanMine under an older Lean toolchain.

.olean files can be read only by the Lean version that wrote them, so running LeanMine's Stage 0
(olean reading) and Stage 3 (MetaM) on a project pinned to an older toolchain needs a LeanMine
binary built with that toolchain. The main source targets Lean v4.35.0; older toolchains differ
only in a few String API names. This script copies the source into compat/<toolchain>/, applies
the renames below, writes lean-toolchain and runs `lake build`.

Usage: python3 make_compat.py v4.22.0-rc2 [v4.25.0-rc2 ...]
"""
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.dirname(HERE)
FILES = ["LeanMine", "LeanMine.lean", "Main.lean", "lakefile.toml"]

# (pattern, replacement): String API of v4.35.0 -> the API of older toolchains.
RENAMES = [
    (r"\.trimAscii\.toString", ".trim"),
    (r"\.trimAscii", ".trim"),
    (r"\(s\.drop rootNorm\.length\)\.toString", "(s.drop rootNorm.length)"),
    (r"\(rel\.dropEnd 6\)\.toString", "(rel.dropRight 6)"),
]


# Further changes for toolchains before the kernel-environment split (v4.17) and the .olean
# module-system parts: used for the PFR benchmark (Lean v4.14.0-rc1).
OLD_RENAMES = [
    (r"\bArray\.replicate\b", "Array.mkArray"),
    (r"Lean\.readModuleDataParts fnames", "(do let r ← Lean.readModuleData fnames[0]!; pure #[r])"),
    (r"Kernel\.Environment\.addDecl env\.toKernelEnv opts decl", "Lean.Environment.addDecl env opts decl"),
    (r"cinfo\.value\? \(allowOpaque := true\)", "(match cinfo with | .opaqueInfo o => some o.value | c => c.value?)"),
    (r" \(loadExts := true\)", ""),
]
OLD_TOOLCHAINS = {"v4.14.0-rc1"}


def version(toolchain):
    """(major, minor, patch) of a toolchain name such as v4.14.0-rc1 or leanprover/lean4:v4.13.0."""
    import re as _re
    m = _re.search(r"v(\d+)\.(\d+)\.(\d+)", toolchain)
    return tuple(int(x) for x in m.groups()) if m else (999, 0, 0)


def is_old(toolchain):
    """Before the kernel-environment split and the .olean module-system parts (v4.17)."""
    return toolchain in OLD_TOOLCHAINS or version(toolchain) < (4, 17, 0)


# Toolchains before v4.14 also lack Array.back!.
VERY_OLD_RENAMES = [
    (r"\.back!", ".back"),
]


def patch_tree(dst, old=False):
    n = 0
    for root, _, files in os.walk(dst):
        if ".lake" in root:
            continue
        for fn in files:
            if not fn.endswith(".lean"):
                continue
            p = os.path.join(root, fn)
            s = open(p).read()
            t = s
            for pat, rep in RENAMES + (OLD_RENAMES if old else []) + (VERY_OLD_RENAMES if old == "very" else []):
                t = re.sub(pat, rep, t)
            if t != s:
                open(p, "w").write(t)
                n += 1
    return n


def build(toolchain):
    dst = os.path.join(HERE, toolchain)
    os.makedirs(dst, exist_ok=True)
    for f in FILES:
        s, d = os.path.join(SRC, f), os.path.join(dst, f)
        if os.path.isdir(s):
            if os.path.isdir(d):
                shutil.rmtree(d)
            shutil.copytree(s, d)
        else:
            shutil.copy2(s, d)
    open(os.path.join(dst, "lean-toolchain"), "w").write(f"leanprover/lean4:{toolchain}\n")
    n = patch_tree(dst, old=("very" if version(toolchain) < (4, 14, 0) else True) if is_old(toolchain) else False)
    print(f"[compat] {toolchain}: patched {n} files; building", flush=True)
    target = ["leanmine"]
    r = subprocess.run(["lake", "build", *target], cwd=dst, capture_output=True, text=True)
    print(r.stdout[-4000:], r.stderr[-4000:], sep="\n")
    return r.returncode


if __name__ == "__main__":
    rc = 0
    for tc in sys.argv[1:]:
        rc |= build(tc)
    sys.exit(rc)
