# Sharp Moment-Constrained Panel Compression and Attainment in Finite-Horizon Order Information

For any prescribed panel of k stopping thresholds, k+1 support values suffice to preserve the mean and every stopping-stage evaluation without increasing a prescribed finite real moment of order p>1. A strictly sharp construction proves that a pth-moment upper bound can force all k+1 atoms for every fixed real p>1, contrasting with the smaller unconstrained generic bound. At every finite horizon, this yields exact compression under moment budgets and an explicit compact coordinate representation of the joint hidden/revealed stopping-value set. A positive fixed mean guarantees an attained minimum retention ratio.

The sharp count is for generic panels, not a claim that every adaptive horizon panel requires the same number. No result here determines an unrestricted sharp retention constant.

- [Read the paper (PDF)](Moment_Constrained_Order_Information.pdf)
- [LaTeX source](Moment_Constrained_Order_Information.tex)
- [Lean 4 source project](Lean/) — all 48 repository-local source dependencies.
  - [Exact final statement audits](Lean/MathProofs/OrderValueMomentPanelAudit.lean)
  - [Sharp panel lower bound for every real power p>1](Lean/MathProofs/OrderValueMomentPowerSharp.lean)
  - [Explicit second-moment panel lower bound](Lean/MathProofs/OrderValueMomentSharpPanel.lean)
  - [Moment-constrained finite-horizon reduction](Lean/MathProofs/OrderValueMomentHorizon.lean)
  - [Attained minimum](Lean/MathProofs/OrderValueMomentHorizonAttainment.lean)
  - [Compact attainable payoff region](Lean/MathProofs/OrderValueMomentHorizonRange.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify with Lean 4

The Lean subdirectory includes Lean 4.22.0, pinned Mathlib manifest, and build entrypoint. No compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
python3 replay.py --jobs 2 --fresh
```

All sources were kernel-checked in the exact published namespace; 26 rebuilt in this verification pass and 22 exact prior independent receipts revalidated. The --fresh flag independently rebuilds every source. The copied sources are byte-identical to their shared canonical versions. [SHA-256 manifest](SOURCE.sha256) covers the paper and proof project. Run `sha256sum -c SOURCE.sha256` to check integrity. This is AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
