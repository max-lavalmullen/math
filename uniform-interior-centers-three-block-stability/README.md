# Uniform Interior Centers of All Three-Block Minimum-Stability Cells

The complete uniform coordinate-floor problem on the nine open sharp three-block minimum-stability cells has sixteen affine pieces. All maximizers are unique except one explicit segment. The actual endpoint supports give eleven unique centers; the closed-domain branchwise maximum is 1/4 at G=1/6. This is a fixed three-block geometry result, not a total-variation inradius classification.

- [Read the paper (PDF)](Uniform_Interior_Center_All_Three_Block_Fibers.pdf)
- [LaTeX source](Uniform_Interior_Center_All_Three_Block_Fibers.tex)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockAllUniformFloorAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)
- [Independent rational audit](Audit/audit.py)

## Verify

    sha256sum -c SOURCE.sha256
    python3 Audit/audit.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
