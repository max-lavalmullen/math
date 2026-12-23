# Exact Finite-Market Guarantees for Expected-Demand Thresholds

Determines the sharp finite-market guarantee for a static selection rule calibrated to a target expected number of qualifying observations when independent, possibly nonidentical values arrive in random order.

- [Read the paper (PDF)](Expected_Demand_Thresholds.pdf)
- [LaTeX source](Expected_Demand_Thresholds.tex)
- [Lean 4 source project](Lean/) — 10 repository-local source files, including the entrypoints and their dependency closure.
  - [ExpectedDemandThresholds.lean](Lean/MathProofs/ExpectedDemandThresholds.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/ExpectedDemandThresholds.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
