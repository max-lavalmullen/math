# Four-Atom Extremizers for Three Offers in Hidden Random Order

Fixes a panel of means and capped expectations, then gives exact conditional extremes for the hidden value and the gain from order disclosure. Every strict retention counterexample reduces to four-point laws.

- [Read the paper (PDF)](Four_Atom_Envelopes.pdf)
- [LaTeX source](Four_Atom_Envelopes.tex)
- [Lean 4 source project](Lean/) — 22 repository-local source files, including the entrypoints and their dependency closure.
  - [OrderValueCapPanel.lean](Lean/MathProofs/OrderValueCapPanel.lean)
  - [OrderValueEnvelopeSharp.lean](Lean/MathProofs/OrderValueEnvelopeSharp.lean)
  - [OrderValueFourAtomModel.lean](Lean/MathProofs/OrderValueFourAtomModel.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/OrderValueCapPanel.lean
lake env lean MathProofs/OrderValueEnvelopeSharp.lean
lake env lean MathProofs/OrderValueFourAtomModel.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
