# Timing Advice and Shared Randomness

Exact finite-capacity minimax timing loss with private and shared randomness. The private law is geometric in ceiling(N/M); the shared law has a truncated geometric least-favorable prior and a matching randomized codebook. Both have an explicit public-obedience timing realization.

- [Paper (PDF)](Timing_Advice_and_Shared_Randomness.pdf)
- [LaTeX](Timing_Advice_and_Shared_Randomness.tex)
- [Lean project](Lean/)
- [Final statements](Lean/MathProofs/DecisionStoppingAdviceFinal.lean)
- [Verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

Lean 4.22.0 with pinned Mathlib; the paper maps operational guarantee and sharpness statements to the source. AI-assisted research directed by Maximilien Laval-Mullen, not externally peer reviewed.
