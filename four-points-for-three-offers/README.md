# Four Support Points Suffice for Three-Offer Order Information

Four atoms per offer preserve all the individual means and both optimal stopping values exactly. The five-strike panel bound is sharp; this does not settle sharpness for the stopping values alone.

- [Read the paper (PDF)](Four_Points_for_Three_Offers.pdf)
- [LaTeX source](Four_Points_for_Three_Offers.tex)
- [Lean 4 source project](Lean/) — 24 repository-local source files, including the entrypoints and their dependency closure.
  - [OrderValueThreeFourPoint.lean](Lean/MathProofs/OrderValueThreeFourPoint.lean)
  - [OrderValueFourPointSharpPanel.lean](Lean/MathProofs/OrderValueFourPointSharpPanel.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/OrderValueThreeFourPoint.lean
lake env lean MathProofs/OrderValueFourPointSharpPanel.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
