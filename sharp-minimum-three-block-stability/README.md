# Sharp Total-Variation Stability at the Minimum of Three-Block Coverage

For pairwise-independent bits of marginal 1/3 in three equal-sized blocks, this theorem gives the sharp constant for total-variation distance to the entire minimum-coverage family, at every positive integer block size. The exact constants grow quadratically for residues zero and one modulo three, and cubically for residue two; the normalized quadratic errors have opposite signs. The bounds have matching positive-excess witnesses.

- [Read the paper (PDF)](Sharp_Minimum_Three_Block_Stability.pdf)
- [LaTeX source](Sharp_Minimum_Three_Block_Stability.tex)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockMinimumStabilityAllAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
