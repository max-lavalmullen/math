# The Low-Mass Correlation Gap under Almost-Full Independence

Shows that the full union indicator attains the exact fixed-marginal bound under `(n−1)`-wise independence and determines the sharp three-wise gap for four coordinates at every low total.

- [Read the paper (PDF)](Three_Wise_Low_Mass_Correlation_Gap.pdf)
- [LaTeX source](Three_Wise_Low_Mass_Correlation_Gap.tex)
- [Lean 4 source project](Lean/) — 18 repository-local source files, including the entrypoints and their dependency closure.
  - [CorrelationGapThreeWiseLowMassAudit.lean](Lean/MathProofs/CorrelationGapThreeWiseLowMassAudit.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/CorrelationGapThreeWiseLowMassAudit.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
