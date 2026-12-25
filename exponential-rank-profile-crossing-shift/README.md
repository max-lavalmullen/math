# The Exponential Rank Profile and Crossing Shift of Fourth-Order-Sharp Hidden-Order Stopping Panels

Every fourth-order-sharp sequence with one arbitrary nonnegative integrable random offer and heterogeneous sure labels has a forced exponential expected-rank-maximum profile, uniformly over all ranks. Its minimal crossing rank has a prescribed second asymptotic term. This is a necessary rigidity result, not a sufficient characterization of extremality or a theorem for multiple random offers.

- [Read the paper (PDF)](Exponential_Rank_Profile_and_Crossing_Shift.pdf)
- [LaTeX source](Exponential_Rank_Profile_and_Crossing_Shift.tex)
- [Supplementary rank-amplification and sensitivity tests](verify_rank_profile.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/OrderValueActiveSecondOrder/FourthOrderRankProfileAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_rank_profile.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The supplementary checker uses exact rational arithmetic and numerical sensitivity checks. It is not the proof. All named theorem statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
