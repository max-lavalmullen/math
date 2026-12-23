# When Do Sure Offers Eliminate the Value of Order Information?

For k independent nonnegative integrable unit-mean random offers and m sure unit offers in uniformly random order, the worst-case hidden-to-announced retention ratio converges uniformly to the ratio of the k random offers with guaranteed fallback 1. Both expected payoffs differ from their guaranteed-fallback counterparts by at most k/(k+m), and so do the ratios and their infima.

**The limiting worst-case retention equals 1 if and only if k ≤ 2.** For every k ≥ 3 an explicit independent two-point-law example bounds the limit above by 246516634/249773107 ≈ 98.6962%. For three random offers, four support points on each marginal suffice exactly to preserve both guaranteed-fallback stopping values and all means. The exact numerical infimum for k ≥ 3 remains open; the theorem settles the vanishing-versus-persistent distinction and gives an exact reduction.

- [Read the paper (PDF)](When_Sure_Offers_Eliminate_Order_Information.pdf)
- [LaTeX source](When_Sure_Offers_Eliminate_Order_Information.tex)
- [Lean 4 source project](Lean/) — all 69 exact repository-local dependencies.
  - [Final theorem audits](Lean/MathProofs/OrderValueSureFallback/FallbackRelease.lean)
  - [Uniform reduction](Lean/MathProofs/OrderValueSureFallback/FallbackFamily.lean)
  - [Exact two-point witness](Lean/MathProofs/OrderValueSureFallback/FallbackWitness.lean)
  - [Four-point support reduction](Lean/MathProofs/OrderValueSureFallback/FallbackCompression.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify with Lean 4

The Lean subdirectory includes Lean 4.22.0, pinned Mathlib manifest, and build entrypoint. No compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
python3 replay.py --jobs 2
```

All sources were independently checked in the exact published namespace. The copied sources are byte-identical to their shared canonical versions. [SHA-256 manifest](SOURCE.sha256) covers the paper and proof project. Run `sha256sum -c SOURCE.sha256` to check integrity. This is AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
