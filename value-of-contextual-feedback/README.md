# The Value of Contextual Feedback

Exact finite worst-incidence decision value when the encoder knows the correct item, the decoder knows a candidate set, and the decoder sends a bounded feedback message before the encoder responds. The complete-family theorem, closed balanced-label law for pairs or binary forward alphabets, sharp hashing limit, exact saturation, fractional pair separation and two-feedback triple obstruction are checked with actual stochastic kernels and shared seeds. The problem is cooperative and finite; no general strategic equilibrium or novelty priority is asserted.

- [Paper (PDF)](Value_of_Contextual_Feedback.pdf)
- [LaTeX](Value_of_Contextual_Feedback.tex)
- [Lean project](Lean/)
- [Final statements](Lean/MathProofs/DecisionFeedbackPaper.lean)
- [Verification audit](LEAN_AUDIT.txt)
- [Independent exact finite tests](verify_feedback.py)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_feedback.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

Lean 4.22.0 with pinned Mathlib. 16 independent kernel-checked source modules and 61 named final statements. AI-assisted research directed by Maximilien Laval-Mullen; not externally peer reviewed.
