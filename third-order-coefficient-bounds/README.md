# Explicit Bounds on the Third-Order Price of Hidden Random Order

For one arbitrary nonnegative integrable random offer and arbitrary deterministic sure labels, the third-order normalized coefficient is bounded below asymptotically by sqrt(6b)/(25 b^2) and above by 4/(5 sqrt(b)), where b=sqrt(2/5). The upper bound is approached as a constructive estimate by actual finite two-point panels at every sufficiently large integer active horizon. The exact coefficient remains open.

- [Read the paper (PDF)](Third_Order_Price_Coefficient_Bounds.pdf)
- [LaTeX source](Third_Order_Price_Coefficient_Bounds.tex)
- [Independent finite-panel and constructive tests](verify_refined_witness.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/OrderValueActiveSecondOrder/ThirdOrderCoefficientAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_refined_witness.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The finite-panel tests use exact rational subset recurrences and structural identities and rational constructive bounds; they are supplementary tests, not the proof. All named theorem statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
