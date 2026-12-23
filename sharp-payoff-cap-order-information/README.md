# The Sharp Payoff-Cap Approximation Error for Finite-Horizon Order Information

For independent nonnegative integrable offers with fixed means, replacing the unrestricted closed joint region of hidden/revealed-order stopping values by a payoff-capped region has an exact worst-case additive approximation error. Both coordinates are approximated from below, with the original means and the unrestricted support-size bound preserved. The sharp error is the sum of the means minus the cap times one minus the product of one minus each mean divided by the cap. A pure escaped-mean boundary point shows that neither coordinate bound can be improved, even against arbitrary bounded integrable laws.

- [Read the paper (PDF)](Sharp_Payoff_Cap_Approximation.pdf)
- [LaTeX source](Sharp_Payoff_Cap_Approximation.tex)
- [Lean 4 source project](Lean/) — all 50 repository-local source dependencies.
  - [Exact final statement audits](Lean/MathProofs/OrderValueHorizonSharpCapAudit.lean)
  - [Mean-proportional cap transformation and sharpness](Lean/MathProofs/OrderValueHorizonSharpCap.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify with Lean 4

The Lean subdirectory includes Lean 4.22.0, pinned Mathlib manifest, and build entrypoint. No compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
python3 replay.py --jobs 2 --fresh
```

All sources were kernel-checked in the exact published namespace; 2 rebuilt in this verification pass and 48 exact prior independent receipts revalidated. The --fresh flag independently rebuilds every source. Copied inputs are byte-identical to their shared canonical versions. [SHA-256 manifest](SOURCE.sha256) covers the paper and proof project. Run `sha256sum -c SOURCE.sha256` to check integrity. This is AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
