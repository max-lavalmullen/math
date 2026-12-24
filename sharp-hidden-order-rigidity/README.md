# Rigidity of Sharp Hidden-Order Stopping Panels

For every family attaining the exact third-order retention coefficient, the normalized average positive sure surplus, random-offer mean, and highest sure amount have determined next-order displacements. The scaled truncated moment and tail probability vanish. A summable finite-population transition estimate also removes the logarithmic loss from the explicit two-point witness, establishing an O(m^-2) one-sided remainder for retention. This does not determine the sharp fourth-order coefficient.

- [Read the paper (PDF)](Rigidity_of_Sharp_Hidden_Order_Panels.pdf)
- [LaTeX source](Rigidity_of_Sharp_Hidden_Order_Panels.tex)
- [Independent exact finite-panel and reciprocal-moment tests](verify_rigidity.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/OrderValueActiveSecondOrder/ThirdOrderRigidityAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_rigidity.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The finite-panel tests use exact rational price identities, hypergeometric sums, and reciprocal factorial moments; they are supplementary tests, not the proof. All named theorem statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
