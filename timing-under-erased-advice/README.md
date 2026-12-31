# Timing under Erased Advice

Exact shared-seed minimax timing loss for a genuine exogenous erasure experiment, all positive asymmetric penalties, and a finite message alphabet. The symmetric private and shared laws are exact, and the shared gain has a sharp affine envelope and two saddle regimes. The decoder does not observe the erasure flag separately. Asymmetric private coding is not claimed solved.

- [Paper (PDF)](Timing_under_Erased_Advice.pdf)
- [LaTeX](Timing_under_Erased_Advice.tex)
- [Lean project](Lean/)
- [Final statements](Lean/MathProofs/DecisionStoppingErasedPaper.lean)
- [Verification audit](LEAN_AUDIT.txt)
- [Independent exact rational tests](verify_saddles.py)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_saddles.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

Lean 4.22.0 with pinned Mathlib; the paper maps the operational guarantee, sharpness and envelope to the source. AI-assisted research directed by Maximilien Laval-Mullen, not externally peer reviewed.
