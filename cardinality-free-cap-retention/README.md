# Cardinality-Free Payoff-Cap Approximation for the Price of Hidden Random Order

For independent nonnegative integrable offers with fixed means, the ratio of the two optimal stopping values (hidden random order and announced order) can be approximated by finite laws with unchanged means and a prescribed payoff ceiling. The error is at most one minus the product of one minus each mean divided by the cap, with a second additive-error-based bound. In the globally normalized problem the error is at most one divided by the payoff cap, independent of the horizon and support-size bound. This is a certified reduction for the unrestricted infimum, not a sharp numerical retention constant.

- [Read the paper (PDF)](Cardinality_Free_Cap_Retention.pdf)
- [LaTeX source](Cardinality_Free_Cap_Retention.tex)
- [Lean 4 source project](Lean/) — all 54 repository-local source dependencies.
  - [Exact final statement audits](Lean/MathProofs/OrderValueHorizonCapRetentionAudit.lean)
  - [Permutation grouping and general information comparison](Lean/MathProofs/OrderValueHorizonJensen.lean)
  - [Multiplicative value bounds](Lean/MathProofs/OrderValueHorizonCapFactor.lean)
  - [Ratio and fixed/global infimum witness](Lean/MathProofs/OrderValueHorizonCapRetention.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify with Lean 4

The Lean subdirectory includes Lean 4.22.0, pinned Mathlib manifest, and build entrypoint. No compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
python3 replay.py --jobs 2 --fresh
```

All sources were kernel-checked in the exact published namespace; 4 rebuilt in this verification pass and 50 exact prior independent receipts revalidated. The --fresh flag independently rebuilds every source. Copied inputs are byte-identical to their shared canonical versions. [SHA-256 manifest](SOURCE.sha256) covers the paper and proof project. Run `sha256sum -c SOURCE.sha256` to check integrity. This is AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
