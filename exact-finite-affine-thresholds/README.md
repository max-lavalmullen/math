# Exact finite optimizer thresholds for equal affine stopping stages

For sufficiently large k, the worst hidden-order loss for k equal affine stages and two sure offers is characterized exactly by two monotone discrete threshold tests on the integer/half-integer lattice. The tests are necessary and sufficient in the critical rectangle; all maximizing lattice points differ by at most one step in each coordinate, hence there are at most four. The maximum signed objective over the full rectangle has a unique zero at the globally optimal loss, even though the rectangle contains infeasible points. This solves the eventual finite grid optimizer for the compactified equal-shift subclass, not the unrestricted finite-valued stopping problem.

- [Read the paper (PDF)](Exact_Finite_Affine_Thresholds.pdf)
- [LaTeX source](Exact_Finite_Affine_Thresholds.tex)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapDiffuseSureGridThresholdFinal.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)
- [Independent exact grid threshold and signed-root audit](Audit/exact-grid-thresholds.py)

## Verify

    sha256sum -c SOURCE.sha256
    python3 Audit/exact-grid-thresholds.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
