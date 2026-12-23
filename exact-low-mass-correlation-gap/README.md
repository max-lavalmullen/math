# The Exact Pairwise-Independent Correlation Gap at Low Total Marginal Mass

Determines the sharp gap at every fixed positive low-total marginal vector in any finite dimension. One explicit law works for all monotone submodular objectives, and the union indicator attains the gap.

- [Read the paper (PDF)](Exact_Low_Mass_Correlation_Gap.pdf)
- [LaTeX source](Exact_Low_Mass_Correlation_Gap.tex)
- [Lean 4 source project](Lean/) — 6 repository-local source files, including the entrypoints and their dependency closure.
  - [CorrelationGapFiniteLowMassPublished.lean](Lean/MathProofs/CorrelationGapFiniteLowMassPublished.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/CorrelationGapFiniteLowMassPublished.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
