# Sharp price of precommitting to an information source

For arbitrary finite marginal signal experiments with binary states and actions, when a first signal is free and the second requires paying delay cost c, robust contingent decisions improve on the best precommitted source by at most max(0,c(1-2c)). The bound is sharp at every cost and the peak is 1/8. The paper also proves an exact formula and pure saddle for binary signal alphabets, and extends the upper bound to normalized unequal statewise utility gaps.

- [Read the paper (PDF)](Sharp_Price_of_Precommitment.pdf)
- [LaTeX source](Sharp_Price_of_Precommitment.tex)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/DecisionStoppingTimingFinal.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)
- [Independent rational cost audit](Audit/general-cost.py)
- [Independent binary saddle and LP audit](Audit/binary-saddle.py)

## Verify

    sha256sum -c SOURCE.sha256
    python3 Audit/general-cost.py
    python3 Audit/binary-saddle.py   # requires scipy
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
