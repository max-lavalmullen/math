# Binary Population Rigidity at the Sharp Fourth Order in Hidden Random Order

Every fourth-order-sharp sequence with one arbitrary nonnegative integrable random offer and heterogeneous sure labels has the same normalized active stage-surplus level counts at every fixed interior height. Replacing the stage-surplus population by its binary threshold indicator changes its total normalized absolute mass by only o(m^(3/4)). The proof identifies microscopic layer densities from two mesoscopic expected maxima. This is a necessary rigidity result, not a sufficient characterization of extremality or a theorem for multiple random offers.

- [Read the paper (PDF)](Binary_Population_Rigidity.pdf)
- [LaTeX source](Binary_Population_Rigidity.tex)
- [Supplementary exact finite-population layer, moment and binary-loss checks](verify_binary_population.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/OrderValueActiveSecondOrder/FourthOrderBinaryPopulationAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_binary_population.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The supplementary checker uses exact rational arithmetic for all finite tests. It is not the proof. All named theorem statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
