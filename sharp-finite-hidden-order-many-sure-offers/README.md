# The Sharp Price of Hidden Random Order with Any Number of Sure Offers

Two independent nonnegative integrable unit-mean offers and any number m of sure unit offers arrive in a uniformly random permutation. This paper determines **the exact worst-case hidden-to-announced-order retention for every finite m**, not just its asymptotic coefficient. The exact formula is a finite maximum of explicit algebraic quantities, obtained by a common weighted-quantile reduction and rational-quadratic maximization. No actual pair attains the infimum for m ≥ 1; three-point marginal laws approach it. For m = 0 the retention is 1.

Examples: 96.86348688% for m = 1, 96.96938457% for m = 2, 97.171712997% for m = 3, 98.33859287% for m = 10, and 99.73194621% for m = 100. These are ratios to the online optimal value with the permutation disclosed, not to the clairvoyant maximum.

- [Read the paper (PDF)](Sharp_Finite_Order_Information_Many_Sure_Offers.pdf)
- [LaTeX source](Sharp_Finite_Order_Information_Many_Sure_Offers.tex)
- [Numerical formula evaluator](evaluate.py) — for example, `python3 evaluate.py 1 2 10 100`.
- [Lean 4 source project](Lean/) — all 70 exact repository-local dependencies.
  - [Final exact theorem and nonattainment audits](Lean/MathProofs/OrderValueManySureFinite/ManySureFiniteRelease.lean)
  - [Exact finite algebraic ratio](Lean/MathProofs/OrderValueManySureFinite/ManySureFiniteSharp.lean)
  - [Three-point sharpness](Lean/MathProofs/OrderValueManySureFinite/ManySureThreePointSharp.lean)
  - [Strict nonattainment](Lean/MathProofs/OrderValueManySureFinite/ManySureFiniteStrict.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify with Lean 4

The Lean subdirectory includes Lean 4.22.0, pinned Mathlib manifest, and build entrypoint. No compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
python3 replay.py --jobs 2
```

All sources were rebuilt in the exact published namespace. The copied sources are byte-identical to their shared canonical versions. [SHA-256 manifest](SOURCE.sha256) covers the paper and proof project. Run `sha256sum -c SOURCE.sha256` to check integrity. This is AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
