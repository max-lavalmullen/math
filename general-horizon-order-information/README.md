# Sharp Panel Compression for Random-Order Stopping at Every Finite Horizon

Gives an exact finite-support reduction for any finite horizon, with a sharp generic mean-plus-strikes support bound and equality of attainable retention ratios. The specialized stopping panels may permit smaller supports; the sharp retention constants remain a separate problem.

- [Read the paper (PDF)](General_Horizon_Order_Information.pdf)
- [LaTeX source](General_Horizon_Order_Information.tex)
- [Lean 4 source project](Lean/) — 41 repository-local source files, including the entrypoints and their dependency closure.
  - [OrderValueGeneralHorizonRelease.lean](Lean/MathProofs/OrderValueGeneralHorizonRelease.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/OrderValueGeneralHorizonRelease.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Original release checksum manifest](General_Horizon_Order_Information_SOURCE.sha256) is preserved byte-for-byte; it uses the historical repository-root paths. The new problem-local manifest below uses the new directory layout.

[Original Lean audit](General_Horizon_Order_Information_LEAN_AUDIT.txt).

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
