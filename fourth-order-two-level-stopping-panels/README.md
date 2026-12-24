# The Fourth-Order Cost of Two-Level Hidden-Order Stopping Panels

For the explicit two-level family with one two-point random offer, optimal leading width and high-label density, the exact fourth-order cost is minimized at a shift of alpha/b and equals -12/25. No sequence of integer parameters with the specified leading scales can improve on that coefficient, even if its rescaled shift diverges. A full sharp fourth-order bound for arbitrary panels remains open.

- [Read the paper (PDF)](Fourth_Order_Two_Level_Stopping_Panels.pdf)
- [LaTeX source](Fourth_Order_Two_Level_Stopping_Panels.tex)
- [Independent exact finite-panel and fourth-order normalization tests](verify_fourth.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/OrderValueActiveSecondOrder/FourthOrderWitnessAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_fourth.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The finite-panel tests use exact rational price identities, hypergeometric sums, and normalized remainder identities; they are supplementary tests, not the proof. All named theorem statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
