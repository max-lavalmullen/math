# Quantitative Rigidity of Sharp Stability toward the Exceptional Three-Block Minimum

For pairwise-independent bits of marginal 1/3 and three blocks of size three, equality in the sharp stability bound toward the minimizing segment holds exactly on a triangle of sorted-count laws. Distance is one half of the third barycentric coordinate; coverage excess is that coordinate divided by 243. Every other law incurs a quantitative penalty of at least one sixth of the mass outside six types. The proof uses 151 exact rational certificates.

- [Read the paper (PDF)](Rigidity_Exceptional_Minimum_Three_Block_Stability.pdf)
- [LaTeX source](Rigidity_Exceptional_Minimum_Three_Block_Stability.tex)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockMinimumThreeSharpFamilyAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
