# The Sharp Price of Hidden Random Order with Two Sure Offers and Two Equal-Mean Random Offers

Two independent arbitrary nonnegative integrable offers of mean one and two sure unit offers arrive in uniformly random order. The exact infimum of the ratio of hidden-order to disclosed-order optimal stopping values is **−1/2 + 3√6/5 ≈ 96.969%**. The result is strict for every integrable instance; a two-atom and three-atom pair approaches the bound. The proof reduces the two unknown laws to an exact two-variable inequality with three affine regions, and it disproves attainment. The unrestricted four-offer problem remains open.

- [Read the paper (PDF)](Sharp_Equal_Mean_With_Two_Sure_Offers.pdf)
- [LaTeX source](Sharp_Equal_Mean_With_Two_Sure_Offers.tex)
- [Lean 4 source project](Lean/) — 45 repository-local sources (including the shared rare-mixture witness).
  - [Sharp finite and integrable theorem, limit and nonattainment](Lean/MathProofs/OrderValueTwoSure/TwoSureRelease.lean)
  - [Exact integrable strict lower bound](Lean/MathProofs/OrderValueTwoSure/TwoSureStrict.lean)
  - [Two-variable scalar certificate](Lean/MathProofs/OrderValueTwoSure/TwoSureSharpScalar.lean)

## Verify with Lean 4

The Lean subdirectory includes the pinned Lean 4.22.0 toolchain, Mathlib manifest, and an entrypoint importing the complete proof. No compiled proof objects are bundled. From the problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/OrderValueTwoSure/TwoSureRelease.lean
```

The named theorem audits cover the actual finite-law and arbitrary integrable-law ratio, strictness, limiting witness, greatest lower bound, and nonattainment. The copied sources are byte-identical to their shared canonical versions. [Lean axiom audit](LEAN_AUDIT.txt) and [SHA-256 manifest](SOURCE.sha256) covers the paper and included proof project. Run `sha256sum -c SOURCE.sha256` to check integrity. This is AI-assisted mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
