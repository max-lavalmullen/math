# The Second-Order Price of Hidden Random Order with Many Sure Offers

Two independent nonnegative integrable unit-mean offers and m sure unit offers arrive in a uniformly random permutation. The exact worst-case retention ratio rho[m], comparing hidden order to disclosed order, is **strictly increasing for every positive integer m**. This paper gives the sharp next term: with c = sqrt(11) − 3 and y* = (sqrt(11) − 1)/5, the limit of sqrt(m) times (c − (m+1)(1−rho[m])) equals g = y* [sqrt(2) + (1−y*) sqrt(2+c)] / (1 + 2y* + 1.5y*²), approximately 0.4596991480. All maximizing breakpoint indices, divided by sqrt(m), converge to sqrt(2) and sqrt(2+c), and their continuous parameter differs from y* by o(m^(-1/4)). The proof is exact, with no numerical certificate.

- [Read the paper (PDF)](Second_Order_Hidden_Order_Many_Sure_Offers.pdf)
- [LaTeX source](Second_Order_Hidden_Order_Many_Sure_Offers.tex)
- [Lean 4 source project](Lean/) — all 83 exact repository-local dependencies.
  - [Final theorem audits](Lean/MathProofs/OrderValueManySureSecondOrder/ManySureSecondOrderRelease.lean)
  - [Sharp second-order limit](Lean/MathProofs/OrderValueManySureSecondOrder/ManySureSecondOrderTrial.lean)
  - [Strict monotonicity](Lean/MathProofs/OrderValueManySureSecondOrder/ManySureMonotoneOne.lean)
  - [All optimizing-parameter locations](Lean/MathProofs/OrderValueManySureSecondOrder/ManySureSecondOrderLocation.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify with Lean 4

The Lean subdirectory includes Lean 4.22.0, pinned Mathlib manifest, and build entrypoint. No compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
python3 replay.py --jobs 2
```

All sources were independently checked in the exact published namespace. The copied sources are byte-identical to their shared canonical versions. [SHA-256 manifest](SOURCE.sha256) covers the paper and proof project. Run `sha256sum -c SOURCE.sha256` to check integrity. This is AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
