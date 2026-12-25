# Two-Level Sure-Offer Rigidity at the Sharp Fourth Order in Hidden Random Order

Every fourth-order-sharp sequence with one arbitrary nonnegative integrable random offer and heterogeneous sure labels has a forced two-level physical sure-amount population in mesoscopic absolute mass. The lower level has a prescribed third-order location, the upper displacement scales as m^-1/2, and every fixed interior level has the same asymptotic high-label count. This is a necessary rigidity result, not a sufficient characterization of extremality or a theorem for multiple random offers.

- [Read the paper (PDF)](Two_Level_Sure_Offer_Rigidity.pdf)
- [LaTeX source](Two_Level_Sure_Offer_Rigidity.tex)
- [Supplementary exact finite-population perturbation and transport checks](verify_physical_rigidity.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/OrderValueActiveSecondOrder/FourthOrderSureAmountRigidityAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_physical_rigidity.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The supplementary checker uses exact rational arithmetic for all finite tests. It is not the proof. All named theorem statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
