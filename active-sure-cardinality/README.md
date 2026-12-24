# The Sharp Asymptotic Price of Hidden Random Order as the Number of Active Sure Offers Grows

With one arbitrary nonnegative integrable random offer and heterogeneous sure values, count the active lower sure labels m after designating a highest sure value B, where F(c) = E[max(X,c)] >= B. For m >= 3, the relative loss from hiding the permutation is at most 2(m-1)/(5(m+1)(m+2)); the asymptotic leading coefficient 2/5 is optimal, witnessed by actual two-point laws along square horizons. For exactly two active lower labels the exact worst-case loss is 2/51 (retention 49/51). No exact finite-m constant is claimed for m >= 3.

- [Read the paper (PDF)](Active_Cardinality_Order_Information.pdf)
- [LaTeX source](Active_Cardinality_Order_Information.tex)
- [Lean 4 source project](Lean/) — all 66 exact repository-local source dependencies.
  - [Exact final statement audits](Lean/MathProofs/OrderValueHeterogeneousSure/CardinalityAudit.lean)
  - [Arbitrary-integrable refined bound](Lean/MathProofs/OrderValueHeterogeneousSure/CardinalityRefined.lean)
  - [Quadratic revealed-value lower bound](Lean/MathProofs/OrderValueHeterogeneousSure/RevealedRefined.lean)
  - [Sharp two-active upper bound](Lean/MathProofs/OrderValueHeterogeneousSure/TwoActive.lean)
  - [Actual labeled repeated-family witnesses](Lean/MathProofs/OrderValueHeterogeneousSure/RepeatedActual.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify with Lean 4

The Lean subdirectory includes Lean 4.22.0, pinned Mathlib manifest, and build entrypoint. No compiled proof objects are bundled. From this problem folder:

    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

Every exact source module was kernel-checked in the published namespace. The --fresh flag independently rebuilds every source. Copied inputs are byte-identical to their shared canonical versions. [SHA-256 manifest](SOURCE.sha256) covers the paper and proof project. Run sha256sum -c SOURCE.sha256 to check integrity. This is AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
