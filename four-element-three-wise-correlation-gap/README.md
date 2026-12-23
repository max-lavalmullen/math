# The Sharp Four-Element Three-Wise Correlation Gap

Proves the exact gap of `16/11` for every nonnegative monotone submodular payoff at arbitrary four-element marginals, using one three-wise independent law for all payoffs.

- [Read the paper (PDF)](Four_Element_Three_Wise_Correlation_Gap.pdf)
- [LaTeX source](Four_Element_Three_Wise_Correlation_Gap.tex)
- [Lean 4 source project](Lean/) — 64 repository-local source files, including the entrypoints and their dependency closure.
  - [CorrelationGapN4ThreeWiseGlobal.lean](Lean/MathProofs/CorrelationGapN4ThreeWiseGlobal.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/CorrelationGapN4ThreeWiseGlobal.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
