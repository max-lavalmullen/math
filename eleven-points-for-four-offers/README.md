# Eleven Support Points Suffice for Four-Offer Order Information

Eleven atoms per offer preserve all four means and both optimal stopping values exactly. The arbitrary nineteen-threshold panel bound is sharp; the four-offer retention ratio and the minimum support required for its special panels remain open.

- [Read the paper (PDF)](Eleven_Points_for_Four_Offers.pdf)
- [LaTeX source](Eleven_Points_for_Four_Offers.tex)
- [Lean 4 source project](Lean/) — 23 repository-local source files, including the entrypoints and their dependency closure.
  - [OrderValueFourOfferRelease.lean](Lean/MathProofs/OrderValueFourOfferRelease.lean)
  - [OrderValueElevenPointSharpPanel.lean](Lean/MathProofs/OrderValueElevenPointSharpPanel.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/OrderValueFourOfferRelease.lean
lake env lean MathProofs/OrderValueElevenPointSharpPanel.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Original release checksum manifest](Eleven_Points_for_Four_Offers_SOURCE.sha256) is preserved byte-for-byte; it uses the historical repository-root paths. The new problem-local manifest below uses the new directory layout.

[Original Lean audit](Eleven_Points_for_Four_Offers_LEAN_AUDIT.txt).

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
