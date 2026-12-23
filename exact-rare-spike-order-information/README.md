# Exact Order-Information Loss at Positive Spike Probability

At sufficiently small positive spike probability, the exact worst ratio in the rare-spike family is a one-variable rational minimum, attained by a two-point third offer. Gives the sharp first-order coefficient with a quadratic remainder. This is not a sharp bound for all triples. Replay with `lake build MathProofs.OrderValueRareShiftExact MathProofs.OrderValueRareShiftRate MathProofs.OrderValueRareShiftAENonneg`.

- [Read the paper (PDF)](Exact_Rare_Spike_Order_Information.pdf)
- [LaTeX source](Exact_Rare_Spike_Order_Information.tex)
- [Lean 4 source project](Lean/) — 83 repository-local source files, including the entrypoints and their dependency closure.
  - [OrderValueRareShiftExact.lean](Lean/MathProofs/OrderValueRareShiftExact.lean)
  - [OrderValueRareShiftRate.lean](Lean/MathProofs/OrderValueRareShiftRate.lean)
  - [OrderValueRareShiftAENonneg.lean](Lean/MathProofs/OrderValueRareShiftAENonneg.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/OrderValueRareShiftExact.lean
lake env lean MathProofs/OrderValueRareShiftRate.lean
lake env lean MathProofs/OrderValueRareShiftAENonneg.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
