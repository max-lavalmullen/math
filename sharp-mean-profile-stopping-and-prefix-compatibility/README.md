# Sharp mean-profile stopping and prefix compatibility

A sharp expectation-profile envelope for bounded submartingales with deterministic increasing costs; a fixed-benchmark refinement; the arbitrary measurable-signal extension of binary robust information acquisition; and a four-state example where separate prefix minima are incompatible, giving an exact two-date guaranteed-value gap of 1/120.

- [Paper (PDF)](Sharp_Mean_Profile_Stopping.pdf)
- [LaTeX](Sharp_Mean_Profile_Stopping.tex)
- [Lean 4 project](Lean/)
- [Final statements](Lean/MathProofs/DecisionStoppingTimingMeanCompatibilityFinal.lean)
- [Verification audit](LEAN_AUDIT.txt)
- [Exact rational profile audit](Audit/audit-mean.py)
- [Primal/dual certificate audit](Audit/audit-incompatibility.py)
- [Finite robust sharpness companion](../sharp-sequential-information-cost-schedule/)

## Verify

    sha256sum -c SOURCE.sha256
    python3 Audit/audit-mean.py
    python3 Audit/audit-incompatibility.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

Lean 4.22.0 with pinned Mathlib. Independent AI-assisted mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
