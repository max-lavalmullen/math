# Uniqueness of the Rare-Spike Extremizer for Order Information

At sufficiently small positive spike probability, no other integrable shoulder law attains the worst ratio in the rare-spike family. An explicit quadratic determines the unique mixing probability. Replay with `lake build MathProofs.OrderValueRareIntegrableExactLaw MathProofs.OrderValueRareShiftExact`.

- [Read the paper (PDF)](Uniqueness_Rare_Spike_Extremizer.pdf)
- [LaTeX source](Uniqueness_Rare_Spike_Extremizer.tex)
- [Lean 4 source project](Lean/) — 101 repository-local source files, including the entrypoints and their dependency closure.
  - [OrderValueRareIntegrableExactLaw.lean](Lean/MathProofs/OrderValueRareIntegrableExactLaw.lean)
  - [OrderValueRareShiftExact.lean](Lean/MathProofs/OrderValueRareShiftExact.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/OrderValueRareIntegrableExactLaw.lean
lake env lean MathProofs/OrderValueRareShiftExact.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
