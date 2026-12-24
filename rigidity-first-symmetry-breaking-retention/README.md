# Quantitative Rigidity at the First Symmetry-Breaking Cardinality in Hidden Random Order

At exactly 42 active lower sure labels, all near-extremizers of the sharp hidden-to-announced retention have the same normalized active profile: eleven lower amounts 2231/2196, thirty-one lower amounts 1, and highest sure amount 17/9 after normalization by the limiting mean. The exact signed inverse of 87 positive dual constraints and the normalization row gives quantitative stability; the random offer must escape its first moment. The probability of any fixed positive normalized payoff vanishes, and any fixed normalized payoff cap is separated from the sharp unrestricted ratio by an explicit positive gap. These claims apply to arbitrary integrable nonnegative laws and allow extra inactive labels. The constants are certified upper bounds, not asserted optimal.

- [Read the paper (PDF)](Rigidity_First_Breaking_Retention.pdf)
- [LaTeX source](Rigidity_First_Breaking_Retention.tex)
- [Independent exact matrix and sharp-certificate verifier](verify_stability42.py)
- [Self-contained Lean 4 source project](Lean/)
  - [Rigidity of the exact 88-dimensional face](Lean/MathProofs/OrderValueStrongAverage/StabilityFace.lean)
  - [Actual integrable normalized theorem](Lean/MathProofs/OrderValueStrongAverage/StabilityNormalized.lean)
  - [Fixed-cap positive-gap theorem](Lean/MathProofs/OrderValueStrongAverage/StabilityBounded.lean)
  - [Final statement audit](Lean/MathProofs/OrderValueStrongAverage/StabilityCapAudit.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_stability42.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The independent checker reconstructs the count-partition coefficients, exact grouped recurrence table, both 88-by-88 inverse products, and all 7656 signed inverse-to-weight inequalities. Lean is pinned to 4.22.0 and Mathlib; no compiled proof objects are bundled. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
