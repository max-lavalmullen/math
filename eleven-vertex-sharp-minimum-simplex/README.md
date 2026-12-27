# The Eleven-Vertex Simplex of Sharp Three-Block Minimum Stability

At raw gap 2/3 (coverage excess 2/81), the complete sharp minimum-stability family is a ten-dimensional simplex with eleven explicit vertices and unique private-coordinate barycentric weights. Its TV diameter is 3/4, attained exactly by a specified vertex against a specified closed edge in either order.

- [Read the paper (PDF)](Eleven_Vertex_Sharp_Minimum_Simplex.pdf)
- [LaTeX source](Eleven_Vertex_Sharp_Minimum_Simplex.tex)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockMinimumThreeDiameterMaximumAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
