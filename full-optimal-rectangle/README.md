# The exact continuous optimizer set for equal affine stopping stages

For sufficiently large k, the full real maximizing set for the equal-affine hidden-order stopping loss is exactly a rectangle of integer width at most one and half-integer height at most one half, in unnormalized lower-value and gap coordinates. Degenerate intervals are permitted. Every maximizing grid set has one, two or four points, never three. This is for the equal-affine subclass, not the unrestricted finite-valued stopping problem.

- [Read the paper (PDF)](Full_Optimal_Rectangle.pdf)
- [LaTeX source](Full_Optimal_Rectangle.tex)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapDiffuseSureFullOptimalSet.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)
- [Independent exact rational interpolation audit](Audit/optimal-rectangle.py)

## Verify

    sha256sum -c SOURCE.sha256
    python3 Audit/optimal-rectangle.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
