# A 95% Guarantee for Hidden Random Order with Three Offers

Improves the 94% general bound to 95% for three independent nonnegative integrable offers. The earlier rare-spike witness gives an upper bound of about 95.76%; the sharp universal constant is not known. Replay with `lake build MathProofs.OrderValueUniversal95AENonneg MathProofs.OrderValueRareInfimum`.

- [Read the paper (PDF)](Three_Offers_95_Percent.pdf)
- [LaTeX source](Three_Offers_95_Percent.tex)
- [Lean 4 source project](Lean/) — 1,889 repository-local source files, including the entrypoints and their dependency closure.
  - [OrderValueUniversal95.lean](Lean/MathProofs/OrderValueUniversal95.lean)
  - [OrderValueUniversal95AENonneg.lean](Lean/MathProofs/OrderValueUniversal95AENonneg.lean)
  - [OrderValueRareInfimum.lean](Lean/MathProofs/OrderValueRareInfimum.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/OrderValueUniversal95.lean
lake env lean MathProofs/OrderValueUniversal95AENonneg.lean
lake env lean MathProofs/OrderValueRareInfimum.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
