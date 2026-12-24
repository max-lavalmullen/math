# The Sharp Third-Order Scale of the Price of Hidden Random Order

For one arbitrary nonnegative integrable random offer and arbitrary deterministic sure labels, the sharp extremal loss multiplied by the number m of active lower labels is 2/5 - 2 sqrt(10)/(25 sqrt(m)) - Theta(m^(-3/4)). The new uniform lower correction and explicit finite two-point construction establish both sides of this scale. Arbitrarily many inactive labels are allowed. The exact third-order constant remains open.

- [Read the paper (PDF)](Third_Order_Price_Scale.pdf)
- [LaTeX source](Third_Order_Price_Scale.tex)
- [Independent finite-panel and constructive tests](verify_third_order.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/OrderValueActiveSecondOrder/ThirdOrderAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_third_order.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The finite-panel tests use exact rational subset recurrences and structural identities and rational constructive bounds; they are supplementary tests, not the proof. All 14 named theorem statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
