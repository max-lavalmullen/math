# Three Offers in Hidden Order: A Guarantee and a Counterexample

For three independent finite laws, the hidden-order optimum retains at least `8/9` of the value when the uniformly random label permutation is announced. An exact rational example disproves `24/25` beyond the two-sure-offer case.

- [Read the paper (PDF)](Three_Offers_Hidden_Order.pdf)
- [LaTeX source](Three_Offers_Hidden_Order.tex)
- [Lean 4 source project](Lean/) — 11 repository-local source files, including the entrypoints and their dependency closure.
  - [OrderValueSpread.lean](Lean/MathProofs/OrderValueSpread.lean)
  - [OrderValueCounterexample.lean](Lean/MathProofs/OrderValueCounterexample.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/OrderValueSpread.lean
lake env lean MathProofs/OrderValueCounterexample.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
