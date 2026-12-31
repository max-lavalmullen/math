# Pathwise Timing and the Price of Obedience

An exact pathwise comparison without convex ambiguity, including random cumulative fees and public obedience. A blind minimax-regret rule transfers adaptive stopping to a precommitted date; arbitrary finite fee catalogs yield an exact matrix game. For bounded fees the saddle is geometric. A two-sided feasible-welfare variation theorem gives the same sharp function with combined downward variation and fees, realized by a seven-action public-information game despite zero unconstrained sender regret.

- [Paper (PDF)](Pathwise_Timing_and_Obedience.pdf)
- [LaTeX](Pathwise_Timing_and_Obedience.tex)
- [Lean project](Lean/)
- [Final statements](Lean/MathProofs/DecisionStoppingPathwiseStrategicFinal.lean)
- [Verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

Lean 4.22.0 with pinned Mathlib; the paper maps operational guarantee and sharpness statements to the source. AI-assisted research directed by Maximilien Laval-Mullen, not externally peer reviewed.
