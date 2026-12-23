# A 94% Retention Bound for Three Offers in Hidden Random Order

For three independent integrable offers, seeing labels only as they arrive retains at least `47/50` of the payoff from knowing the permutation in advance. The proof checks an exact dyadic cover; the constant is not claimed to be sharp. Replay with `lake build MathProofs.OrderValueUniversal94 MathProofs.OrderValueExactTransfer`.

- [Read the paper (PDF)](Three_Offers_94_Percent.pdf)
- [LaTeX source](Three_Offers_94_Percent.tex)
- [Lean 4 source project](Lean/) — 751 repository-local source files, including the entrypoints and their dependency closure.
  - [OrderValueUniversal94.lean](Lean/MathProofs/OrderValueUniversal94.lean)
  - [OrderValueExactTransfer.lean](Lean/MathProofs/OrderValueExactTransfer.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/OrderValueUniversal94.lean
lake env lean MathProofs/OrderValueExactTransfer.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
