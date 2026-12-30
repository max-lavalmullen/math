# Sharp dynamic incompatibility

Restricting nature to joint laws minimizing every fixed-date Bayes accuracy can strictly overestimate the robust adaptive stopping value, even in binary classification. A sharp bound of (3−2√2)/8 is attained for a three-date model with arbitrary measurable first experiment, one-sided middle experiment, and fully revealing final experiment. The proof uses mass-conserving overlap projection and transport accounting.

- [Paper (PDF)](Sharp_Dynamic_Incompatibility.pdf)
- [LaTeX](Sharp_Dynamic_Incompatibility.tex)
- [Lean project](Lean/)
- [Final statements](Lean/MathProofs/DecisionStoppingTimingDynamicConflictMeasureFinal.lean)
- [Verification audit](LEAN_AUDIT.txt)
- [Exact transport audit](Audit/audit-transport.py)
- [Exact structured witness and audit](Audit/audit-conflict.py)

## Verify

    sha256sum -c SOURCE.sha256
    python3 Audit/audit-transport.py
    python3 Audit/audit-conflict.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

Lean 4.22.0 with pinned Mathlib. Independent AI-assisted research directed by Maximilien Laval-Mullen, not externally peer reviewed.
