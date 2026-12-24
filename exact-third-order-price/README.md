# The Exact Third-Order Price of Hidden Random Order

For one arbitrary nonnegative integrable random offer and arbitrary deterministic sure labels, the sharp third-order correction to optimal hidden-versus-announced random-order retention is 4/(5 sqrt(b)) times m^(-7/4), where b=sqrt(2/5) and m is the active lower-sure-label count. The universal family lower bound and actual two-point construction at every sufficiently large integer active horizon match.

- [Read the paper (PDF)](Exact_Third_Order_Price_of_Hidden_Random_Order.pdf)
- [LaTeX source](Exact_Third_Order_Price_of_Hidden_Random_Order.tex)
- [Independent finite-panel and joint transient tests](verify_exact_transient.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/OrderValueActiveSecondOrder/ThirdOrderExactCoefficientAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_exact_transient.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The finite-panel tests use exact rational subset recurrences, grouped rank formulas, structural identities, and the coupled transient budget; they are supplementary tests, not the proof. All named theorem statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
