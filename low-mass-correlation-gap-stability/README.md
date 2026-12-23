# Stability of the Sharp Low-Mass Pairwise-Independent Correlation Gap

Classifies all objectives attaining the sharp low-mass gap. The deficit controls the distance from a scaled nonempty-set indicator, with an optimal quadratic dependence on the least positive marginal.

- [Read the paper (PDF)](Low_Mass_Correlation_Gap_Stability.pdf)
- [LaTeX source](Low_Mass_Correlation_Gap_Stability.tex)
- [Lean 4 source project](Lean/) — 17 repository-local source files, including the entrypoints and their dependency closure.
  - [CorrelationGapFiniteLowMassStabilityAudit.lean](Lean/MathProofs/CorrelationGapFiniteLowMassStabilityAudit.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/CorrelationGapFiniteLowMassStabilityAudit.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
