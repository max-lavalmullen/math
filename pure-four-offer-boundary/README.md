# The Sharp Price of Hidden Random Order on the Pure Four-Offer Compactified Boundary

Every pure four-stage model, where each stopping stage for nonnegative continuation levels is either t+a (pure escaped first moment) or max(a,t) (sure offer), is in the closure of actual finite-law stopping pairs at the specified means. The hidden-order value is at least 24/25 of the revealed-order value. The constant is attained by the compactified stages t, 1+t, max(1,t), and max(3/2,t), with H=2 and R=25/12. The result excludes that pure subclass as a global minimizer whenever the unrestricted four-offer infimum is below 24/25; it does not solve the unrestricted four-offer problem.

- [Read the paper (PDF), including rational certificate](Pure_Four_Offer_Boundary.pdf)
- [LaTeX source](Pure_Four_Offer_Boundary.tex)
- [Lean 4 source project](Lean/) — all 63 exact repository-local source dependencies.
  - [Exact final statement audits](Lean/MathProofs/OrderValuePureBoundary/Audit.lean)
  - [Two escaped and two sure certificate](Lean/MathProofs/OrderValuePureBoundary/TwoEscapedAffine.lean)
  - [All 16 assignments and actual four-label theorem](Lean/MathProofs/OrderValuePureBoundary/FourPureBoundary.lean)
  - [Exact finite permutation bridge](Lean/MathProofs/OrderValuePureBoundary/FourGenericBridge.lean)
  - [Closure semantics and attaining compactified witness](Lean/MathProofs/OrderValuePureBoundary/FourPureCompact.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify with Lean 4

The Lean subdirectory includes Lean 4.22.0, pinned Mathlib manifest, and build entrypoint. No compiled proof objects are bundled. From this problem folder:

    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

Every exact source module was kernel-checked in the published namespace. The --fresh flag independently rebuilds every source. Copied inputs are byte-identical to their shared canonical versions. [SHA-256 manifest](SOURCE.sha256) covers the paper and proof project. Run sha256sum -c SOURCE.sha256 to check integrity. This is AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
