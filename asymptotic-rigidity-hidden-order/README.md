# Asymptotic Rigidity of Extremal Panels for Hidden Random Order

For one arbitrary nonnegative integrable random offer and arbitrary deterministic sure labels, we derive quantitative necessary structure of extremizing panels. First-order optimality forces normalized active sure values to concentrate at one, the distinguished top amount to tend to two, and every fixed capped normalized first moment of the random offer to vanish. Second-order optimality forces the first crossing of the average revealed continuation surplus to occur at rank asymptotic to `sqrt(2m/5)`. Arbitrarily many inactive labels are allowed. The paper does not solve the multi-random-offer problem or classify finite optimal profiles.

- [Read the paper (PDF)](Asymptotic_Rigidity_Hidden_Order.pdf)
- [LaTeX source](Asymptotic_Rigidity_Hidden_Order.tex)
- [Independent finite-panel tests](verify_rigidity.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/OrderValueActiveSecondOrder/RigidityAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_rigidity.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The finite-panel tests use exact rational subset recurrences and structural identities (high-precision decimals for the irrational crossing constant); they are supplementary tests, not the proof. All 18 named theorem statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
