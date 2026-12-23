# Rare Spikes and the Value of Order Information in Three-Offer Stopping

With one sure offer and one rare spike, the sharp limiting retention is `(267 + 4√102)/321`. At sufficiently small positive spike probability `e`, the worst retention in this family exceeds that limit by between `e/10800` and `e`. This is a result for the rare-spike family, not a sharp bound for all triples. Replay with `lake build MathProofs.OrderValueShoulderIntegrable MathProofs.OrderValueRareUniformRatio MathProofs.OrderValueRareFixedWitness`.

- [Read the paper (PDF)](Rare_Spikes_Order_Information.pdf)
- [LaTeX source](Rare_Spikes_Order_Information.tex)
- [Lean 4 source project](Lean/) — 71 repository-local source files, including the entrypoints and their dependency closure.
  - [OrderValueRareUniformRatio.lean](Lean/MathProofs/OrderValueRareUniformRatio.lean)
  - [OrderValueRareFixedWitness.lean](Lean/MathProofs/OrderValueRareFixedWitness.lean)
  - [OrderValueShoulderIntegrable.lean](Lean/MathProofs/OrderValueShoulderIntegrable.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/OrderValueRareUniformRatio.lean
lake env lean MathProofs/OrderValueRareFixedWitness.lean
lake env lean MathProofs/OrderValueShoulderIntegrable.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
