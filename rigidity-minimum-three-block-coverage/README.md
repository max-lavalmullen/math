# Rigidity of the Minimum Three-Block Coverage Law, with One Exceptional Size

For pairwise-independent bits of marginal 1/3 in three equally sized blocks, the minimum expected coverage is attained by a unique sorted-count distribution at every positive size except three. At size three the entire minimizing family is a segment of total-variation diameter 2/3. Every equality point of the cubic minorant is classified, and all realizing laws and the exact exceptional distance range are verified.

- [Read the paper (PDF)](Rigidity_Minimum_Three_Block_Coverage.pdf)
- [LaTeX source](Rigidity_Minimum_Three_Block_Coverage.tex)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockMinimumRigidityAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
