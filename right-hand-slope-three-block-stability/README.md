# The Right-Hand Slope at the Sharp Three-Block Coverage Stability Endpoint

For every block size L at least two, the exact worst nearest-optimum total-variation distance has a nonzero affine interval immediately to the right of the last homogeneous equality point. Its slope is positive and strictly smaller than the homogeneous constant. The exact all-size slope formula has 21 residue-class asymptotics; nine classes share a scaled limit of 23/96. The exceptional size twelve is covered by a separate five-point witness.

- [Read the paper (PDF)](Right_Hand_Slope_Three_Block_Stability.pdf)
- [LaTeX source](Right_Hand_Slope_Three_Block_Stability.tex)
- [Exact finite-size slope and interval table](next-finite-table.csv)
- [Eventual signed certificate table](eventual-search.json)
- [Eventual witness polynomial table](eventual-witness.json)
- [Certified residue-class limits and error bounds](next-rate-search.json)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockEndpointNextAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
