# Verification record

The [source guide](../SOURCE.md) and [formal correspondence](../FORMALIZATION.md) separate the market interpretation, the mathematical proof and the checked statements. The checks below concern this preprint; none is a conference review or a result of running a public continuous-integration service.

## Lean

* Lean v4.33.1, x86_64 Linux, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
* Mathlib v4.33.1, commit `0df444a360eaa60ab8c11dca51a86af692955474`, with the [pinned dependencies](../lean/lake-manifest.json).
* [Successful compilation log](lean-runs.tsv): ten source modules, then [Audit](../lean/Audit.lean). Each row refers to the SHA-256 of the packaged source and the compiler output. Total measured duration of these successful invocations: 141.953 seconds. Maximum observed process RSS: 1,282,892 KiB. Every exit code is zero.
* With the compiled dependencies available on the module path, each source unit was checked with `lean -j1 -DwarningAsError=true -o <unit>.olean <unit>.lean` in the recorded dependency order; the final audit omitted the output option. The project module directory was isolated from the dependency path. Previously generated project modules were checked against their source and object hashes before reuse. This is a producer compilation record, not an independent rebuild from a new machine.
* The first ten units emitted no diagnostics. [Audit output](axioms.txt) contains all 48 requested declarations, each reporting only `propext`, `Classical.choice` and `Quot.sound`. The names and ordering are in the audit file. No placeholders or custom axioms are used.
* For ordinary Lake-based reproduction see the [README](../README.md). Timings there can differ. An earlier source revision produced a warning about unused automatically included typeclass variables. The included proof explicitly omits those variables where unnecessary; only the final files' measurements appear here.

## Exact numerical and combinatorial checks

Run the three Python files in the order in the README. [Output](replay.txt) records the following checks with integer or rational operations only.

1. [model.py](model.py) evaluates the example and the displayed profiles for 105 revenue-collapse instances and 69 sharpness instances. It tests unilateral deviations by their winning thresholds, not a floating-point grid.
2. [all_profiles.py](all_profiles.py) uses Fourier–Motzkin elimination with strict inequalities. It enumerates 1,609 candidate polyhedra for six markets and their poolings, finds 96 feasible cells, and excludes 288 failure conditions. These are counts of cells and tested predicates, **not** counts of equilibria.
3. [floor.py](floor.py) checks 5,103 breakpoints in 1,022 rational partitions and 30 geometric equality cases for the inequality in §4.

A separate adversarial review of the mathematical argument, including the common-priority assumption and the two-cluster scaling argument, used independently implemented rational tests. In particular, testing candidate tie rays, rather than relying on the Fourier–Motzkin script, recovered the three-user singleton and the two-cluster intervals. This is an independent computational cross-check of the mathematics, not an independent kernel replay. Finite tests do not prove the assertions for arbitrary markets.

## Manuscript

[Two runs](tex-runs.tsv) with pdfTeX 1.40.26 (TeX Live 2025/dev/Debian) in PDFLaTeX mode, shell escape disabled. The [five-page PDF](../paper/main.pdf) and [LaTeX source](../paper/main.tex) accompany the proofs.
