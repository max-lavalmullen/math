# The Complete Stability Profile toward the Exceptional Three-Block Minimum

For pairwise-independent bits of marginal 1/3 in three blocks of size three, the exact worst distance to the minimizing segment at each prescribed coverage excess has nine affine pieces. The profile is nonconcave and can be decreasing. The sharp maximizing family is nonconvex at raw gap 1/8. All 1,359 signed moment certificates and endpoint witnesses are verified in Lean 4.

- [Read the paper (PDF)](Global_Minimum_Three_Block_Stability.pdf)
- [LaTeX source](Global_Minimum_Three_Block_Stability.tex)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockMinimumThreeGlobalAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
