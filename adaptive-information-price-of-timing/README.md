# Adaptive Information and the Price of Timing

A sharp decision-specific comparison under ambiguous dependence. For a finite payoff table, let L be the minimax blind-action regret against the statewise oracle. With deterministic nondecreasing fees c, the adaptive stopping premium over the best independent observation date is at most Gamma = sum (1-c_i/L)_+ (c_i-c_{i-1}). The bound is attained for every table and schedule with positive L. The same date distribution and common mixture of full-history action plans work across all feasible joint laws. Separate compatibility accounting quantifies an additional deterministic-date restriction.

- [Paper (PDF)](Adaptive_Information_and_the_Price_of_Timing.pdf)
- [LaTeX](Adaptive_Information_and_the_Price_of_Timing.tex)
- [Lean project](Lean/)
- [Final statements](Lean/MathProofs/DecisionStoppingGrandSynthesisFinal.lean)
- [Verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

Lean 4.22.0 with pinned Mathlib; the paper maps operational guarantee and sharpness statements to the source. AI-assisted research directed by Maximilien Laval-Mullen, not externally peer reviewed.
