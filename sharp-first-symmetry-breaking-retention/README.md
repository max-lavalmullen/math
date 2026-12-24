# The Sharp Price of Hidden Random Order at the First Symmetry-Breaking Cardinality

For one arbitrary nonnegative integrable random offer and arbitrary deterministic sure offers, the exact worst-case retention at 42 active lower sure labels is 45406349082953/45745262998392. This infimum is not attained with positive announced value. The matching finite-law limit has eleven lower values 2231/2196, thirty-one values 1, highest value 17/9 and a rare-spike two-point random variable. All 8 final statements passed Lean verification.

- [Read the paper (PDF)](Sharp_First_Breaking_Retention.pdf)
- [LaTeX source](Sharp_First_Breaking_Retention.tex)
- [Independent exact rational verifier](verify42.py)
- [Self-contained Lean 4 source project](Lean/)
  - [Exact integrable stopping bound](Lean/MathProofs/OrderValueStrongAverage/Actual42.lean)
  - [Actual finite-law sharpness](Lean/MathProofs/OrderValueStrongAverage/Affine42Witness.lean)
  - [Strict nonattainment](Lean/MathProofs/OrderValueStrongAverage/Strict42.lean)
  - [Final statement audit](Lean/MathProofs/OrderValueStrongAverage/Affine42StrictAudit.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify42.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The independent checker reconstructs the count-partition coefficients and exact grouped recurrence table in two different ways. Lean is pinned to 4.22.0 and Mathlib; no compiled proof objects are bundled. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
