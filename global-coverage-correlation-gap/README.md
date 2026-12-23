# The Global Coverage Correlation Gap under Almost-Full Independence

Removes the low-total assumption for weighted coverage and proves that a single parity law attains the sharp guarantee for all features.

- [Read the paper (PDF)](Global_Coverage_Correlation_Gap.pdf)
- [LaTeX source](Global_Coverage_Correlation_Gap.tex)
- [Lean 4 source project](Lean/) — 16 repository-local source files, including the entrypoints and their dependency closure.
  - [CorrelationGapCoverageGlobal.lean](Lean/MathProofs/CorrelationGapCoverageGlobal.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/CorrelationGapCoverageGlobal.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
