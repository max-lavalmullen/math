# The Exact Distance Range of Sharp Three-Block Coverage Stability Laws

The set of distances from the optimal sorted-count laws along the sharp stability equality families is an explicit closed interval for every positive integer block size. At size 1 the maximum is 4/9, and at size 12 it is 208/1701. The ordinary cases have an exact Cramer formula and finite tables; the eventual classes have three asymptotic regimes: scaled distance L*D tends to 245/108 for active-edge classes, and unscaled D tends to 29/36 or 7/36 for balanced classes. Every intermediate distance is realized by actual pairwise-independent membership laws.

- [Read the paper (PDF)](Distance_Range_Three_Block_Stability.pdf)
- [LaTeX source](Distance_Range_Three_Block_Stability.tex)
- [All 72 finite fallback cases (CSV)](distance-finite-table.csv)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockSharpDistanceAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
