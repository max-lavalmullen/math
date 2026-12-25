# The Sharp Fourth-Order Price of Hidden Random Order

For one arbitrary nonnegative integrable random offer and heterogeneous sure amounts (including inactive labels), the sharp fourth-order coefficient of the normalized cost is -12/25. The universal sequence lower bound and matching two-level witness together determine the fourth-order asymptotic supremum of the hidden-order price. The result is unrestricted within the one-random-offer model, not a theorem about multiple independent nonconstant offers. No rate assumption on convergence to the leading optimal scales is required.

- [Read the paper (PDF)](Sharp_Fourth_Order_Hidden_Order.pdf)
- [LaTeX source](Sharp_Fourth_Order_Hidden_Order.tex)
- [Independent exact finite-population layer, centered-rank, and triangle tests](verify_global.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/OrderValueActiveSecondOrder/FourthOrderGlobalAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_global.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The supplementary exact rational checks cover layer comparison, centering, and triangle bounds. They are not the proof. All named theorem statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
