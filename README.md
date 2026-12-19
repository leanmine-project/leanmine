# LeanMine

LeanMine reads the compiled `.olean` files of a Lean 4 project and of the Mathlib version it
depends on, and ranks the project's theorems by how likely they are to move into Mathlib. It looks
at what each statement and proof depends on: how many of the project's own definitions a statement
needs, whether its module depends on other project modules, and whether Mathlib already proves it in
one step. It uses no language model. LeanMine is written in Lean 4 and has no dependencies besides
Lean.

This repository holds the tool and a pipeline that runs it on any Lake project. It accompanies the
paper

> Michael Alexander and Philipp Petersen. *Theorem Reuse and the Language of a Formalization.* 2026.

The scripts, frozen protocols and results of the paper's experiments are archived separately:
TODO-LINK.

## Requirements

- [elan](https://github.com/leanprover/elan). The pipeline installs each project's Lean toolchain
  itself.
- git and Python 3. Scoring also needs numpy.
- Disk space. A built project with its Mathlib takes 5 to 10 GB. Labels need a full clone of
  mathlib4, about 0.6 GB.

## Rank the theorems of your project

The project must be built (`lake build`).

```bash
git clone https://github.com/leanmine-project/leanmine && cd leanmine
python3 pipeline/leanmine.py run --project-dir /path/to/your/project
```

`.olean` files can be read only by the Lean version that wrote them, so the pipeline first builds
LeanMine with your project's toolchain (into `work/tool/<toolchain>/`, once). It then writes to
`out/<project>/`:

- `ranking.tsv`: one row per theorem, in the order of ranking v3, with the ranks of v2 and v1 and
  the main features;
- `leanmine.json`: the full report, including Mathlib's nearest statements, the one-step coverage
  checks and the axioms of every theorem;
- `leanmine.log`: the run's log.

On `lml`, a project of 270 theorems, the ranking took 2.5 minutes with 6 threads. Most of the
time goes to Stage 3, which imports the project into Lean and tests whether Mathlib already proves
each statement in one step, and to a bounded library search (`exact?`) on the leading candidates.

`python3 pipeline/leanmine.py tool <toolchain>` builds the executable for a toolchain and prints its
path; `leanmine --help` lists its options. The pipeline is the supported way to call it, because it
sets the search path and the Lean installation for the project.

## The three rankings

One run produces three rankings (section "Ranking by dependence on the ambient library" of the
paper). All three put last the theorems that Mathlib already proves in one step (a *covered*
theorem) and numerical bookkeeping lemmas (*glue*).

- **v1** prefers statements and proofs that use few of the project's own constants, then larger
  proofs.
- **v2** treats a project constant declared in a module that imports no other project module as
  *portable*: it could move to Mathlib with its module. It then sorts by a weighted sum of seven
  features, with weights fitted on the Carleson and PFR projects.
- **v3** first ranks theorems in the project's upstreaming folder, a module path whose second
  component is `Mathlib`, `ForMathlib`, `ToMathlib`, `MathlibExtra` or `MathlibExtras`. Within each
  tier it sorts as v2. In a project without such a folder v3 is v2.

## Check a ranking against later transfers

For a project with a history, the pipeline ranks an earlier version (the *cutoff*), finds the
theorems that later moved to Mathlib, and scores the ranking.

```bash
python3 pipeline/leanmine.py list        # the 23 projects of the paper, with their pinned commits
python3 pipeline/leanmine.py all lml     # fetch, build, rank, label, score
```

`all` runs four steps, which can also be run one at a time:

1. `fetch <project>` clones the project, checks out the cutoff commit, and builds it
   (`lake exe cache get`, `lake build`).
2. `run <project>` ranks the cutoff's theorems.
3. `labels <project>` finds the theorems that moved to Mathlib between the cutoff and the end point.
   It reads only the git histories of the project and of Mathlib. A theorem counts as a
   *documented transfer* if it was removed from the project and a declaration matching it was added
   to Mathlib after the cutoff (`pipeline/labels.py` describes the rule).
4. `score <project> [...]` reports the transfers among the first 100 theorems and the AUC for v3, v2,
   v1 and two baselines computed from the source: **Imports2** (modules that import no other project
   module first, then longer proofs) and **Directory2** (the upstreaming folder first). It adds
   bootstrap intervals, resampling modules, for the differences. With several projects it also
   reports pooled numbers.

`fetch --repo OWNER/NAME --src-dir ROOT --cutoff-date 2025-01-01` runs the same procedure on a
project outside the list.

## Settings

Environment variables:

| variable | meaning | default |
|---|---|---|
| `LEANMINE_WORK` | clones, builds and tool builds | `work/` |
| `LEANMINE_OUT` | rankings, labels and scores | `out/` |
| `ELAN_HOME` | elan installation | `~/.elan` |
| `LEANMINE_MATHLIB_GIT` | an existing full clone of mathlib4, for labels | `work/mathlib4`, cloned on demand |
| `LEANMINE_THREADS` | worker threads | number of CPUs |

## Repository layout

| path | contents |
|---|---|
| `LeanMine/`, `LeanMine.lean`, `Main.lean`, `lakefile.toml` | the tool (Stages 0 to 4 and the rankings) |
| `pipeline/leanmine.py` | the command-line pipeline |
| `pipeline/projects.json` | the paper's projects with pinned commits |
| `pipeline/labels.py`, `pipeline/common.py` | the label procedure of the paper |
| `pipeline/scoreboard.py` | the scoreboard of the paper and the two baselines |
| `compat/make_compat.py` | the renames that build the tool under older Lean toolchains |

## Relation to the paper's frozen tool

The tool is the frozen v4 tool of the paper, whose rankings are v3's. Two parts are left out: a
discovery mode for a separate project, and an executable for experiments on statement structure.
Neither ran in a ranking, so the report and the three rankings are unchanged. The label procedure
is the paper's, unchanged. `pipeline/scoreboard.py` keeps the functions of the paper's scoreboard
that score a ranking, unchanged, without the commands for the paper's own rounds.

## Citation

See [CITATION.cff](CITATION.cff).

## Use of AI assistance

We used Claude (Anthropic), Gemini (Google) to help write the code in this repository, under our direction.
The tool itself calls no language model when it runs.
