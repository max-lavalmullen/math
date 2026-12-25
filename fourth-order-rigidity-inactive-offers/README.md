# Fourth-Order Rigidity and Inactive-Offer Neutrality in Hidden Random Order

Every fourth-order-sharp sequence with one arbitrary nonnegative integrable random offer has a forced first correction to the normalized crossing slope and a stronger high-surplus intensity rate. Three rank certificate slacks vanish on their exact scales; inactive labels change the retention ratio by o(m^-2), and the random-offer truncated mean is o(d/m). The theorem requires no bounded-support assumption or restrictions on heterogeneous sure labels.

- [Read the paper (PDF)](Fourth_Order_Rigidity_and_Inactive_Offers.pdf)
- [LaTeX source](Fourth_Order_Rigidity_and_Inactive_Offers.tex)
- [Independent symbolic cancellation and exact finite slack tests](verify_rigidity.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/OrderValueActiveSecondOrder/FourthOrderRigiditySlackAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_rigidity.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The supplementary checker uses SymPy for the completed-square identity and exact rational arithmetic for physical residual inequalities (install SymPy first). It is not the proof. All named theorem statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
