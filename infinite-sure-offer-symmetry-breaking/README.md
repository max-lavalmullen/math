# Infinite Symmetry Breaking in the Price of Hidden Random Order

For every integer k ≥ 20, a finite panel with one two-point offer and k⁴+1 deterministic offers strictly beats the entire repeated-lower finite-law family at that active cardinality. The scaled loss of that family is at most 2/5 − 2/(5k²), while the explicit two-type panel exceeds it. This extends the finite 44-offer counterexample to infinitely many horizons, not the unrestricted optimum or earliest symmetry-breaking horizon.

- [Read the paper (PDF)](Infinite_Symmetry_Breaking.pdf)
- [LaTeX source](Infinite_Symmetry_Breaking.tex)
- [Self-contained Lean 4 source project](Lean/) — all 82 exact repository-local dependencies.
  - [Final statement audit](Lean/MathProofs/OrderValueSureSymmetry/InfiniteAudit.lean)
  - [Exact grouped subset gap](Lean/MathProofs/OrderValueSureSymmetry/GroupClosedForm.lean)
  - [Actual finite-law construction and repeated-family theorem](Lean/MathProofs/OrderValueSureSymmetry/InfiniteGroupWitness.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The project pins Lean 4.22.0 and Mathlib, with no bundled compiled objects. Source copies exactly match canonical shared sources. Main claims passed the exact source closure, final statement and standard-axiom audit. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
