# Sharp Stability toward the Exceptional Minimum Three-Block Coverage Family

For pairwise-independent bits of marginal 1/3 in three blocks of size three, the sharp total-variation stability constant toward the entire minimizing segment is 243/2. An explicit four-type distribution attains equality at positive excess 1/243 and distance 1/2. The endpoint and opposite-slope inequalities are certified by 151 exact rational moment duals.

- [Read the paper (PDF)](Sharp_Stability_Exceptional_Minimum_Three_Block.pdf)
- [LaTeX source](Sharp_Stability_Exceptional_Minimum_Three_Block.tex)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockMinimumThreeStabilityAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
