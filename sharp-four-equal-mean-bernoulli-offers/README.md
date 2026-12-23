# The Sharp Price of Hidden Random Order for Four Equal-Mean Bernoulli Offers

For four independent scaled Bernoulli offers with unit means and a uniformly random arrival order, the exact infimum of hidden-order optimal payoff divided by announced-order optimal payoff is **(816 + 100√3)/1019 ≈ 97.076%**. The infimum is not attained at positive probabilities. The unique sorted equality point in the continuous stage-function extension has probabilities 0, (3−√3)/2, 2−2√3/3, and 1. A verified rare-mixture witness shows that arbitrary equal-mean laws can have retention approaching −1/2 + 3√6/5 ≈ 96.969% This is an upper bound on the broader problem, not its sharp value.

- [Read the paper (PDF)](Sharp_Four_Equal_Bernoulli_Order_Information.pdf)
- [LaTeX source](Sharp_Four_Equal_Bernoulli_Order_Information.tex)
- [Lean 4 source project](Lean/) — 159 repository-local source files, including 136 new modules and 23 existing dependencies.
  - [Main theorem and equality characterization](Lean/MathProofs/OrderValueFourBernoulli/BernVertexAllRelease.lean)
  - [Exact global cover](Lean/MathProofs/OrderValueFourBernoulli/BernVertexAllRawGlobal.lean)
  - [Finite non-Bernoulli counterexample](Lean/MathProofs/OrderValueFourBernoulli/EqualFourMixtureCounterexample.lean)
  - [Rare-mixture limit](Lean/MathProofs/OrderValueFourBernoulli/EqualFourMixedLimitWitness.lean)
- [Exact rational certificate](certificate/) and [independent replay](certificate/replay.py)

## Verify with Lean 4

The Lean subdirectory includes the pinned Lean 4.22.0 toolchain, Mathlib manifest, and an entrypoint importing the complete proof. No compiled proof objects are bundled. From the problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/OrderValueFourBernoulli/BernVertexAllRelease.lean
lake env lean MathProofs/OrderValueFourBernoulli/EqualFourMixedLimitWitness.lean
```

The 91 certificate modules check all 1,201 leaves and compose 271 disjoint subtrees of the entire cube. The checked final statements include the sharp infimum, finite strictness, nonattainment, sorted equality iff, and the actual finite-law payoff identities. All project sources are exact copies of the shared canonical library. The separate Python replay is an independent exact-rational check of the vertex inequalities, not a substitute for the Lean proof:

```sh
python3 certificate/replay.py
```

[Lean axiom audit](LEAN_AUDIT.txt) and [SHA-256 manifest](SOURCE.sha256) covers the paper and included proof project. Run `sha256sum -c SOURCE.sha256` from this folder to check integrity. This is AI-assisted mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
