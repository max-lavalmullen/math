# Sharp Stability in an Arbitrary Bounded Stage-Neighborhood of the Three-Offer Extremizer

The first three independent nonnegative integrable offers may vary arbitrarily with the fourth mean epsilon, provided their stage functions differ from the compactified sharp triple by O(epsilon) on [0,5]. The fourth law is unrestricted beyond its mean. The sharp ratio slope is approximately 0.01581354. This rules out all bounded stage-scaled perturbations, not the global four-offer problem.

- [Read the paper (PDF)](Bounded_Stage_Neighborhood.pdf)
- [LaTeX source](Bounded_Stage_Neighborhood.tex)
- [Lean 4 source project](Lean/) — all 128 repository-local source dependencies.
  - [Exact final statement audits](Lean/MathProofs/OrderValueBoundedNeighbourhoodAudit.lean)
  - [Main arbitrary-law theorem](Lean/MathProofs/OrderValueNeighbourhoodResult.lean)
  - [Labelled knot compactification](Lean/MathProofs/OrderValueLabelledKnot.lean)
  - [Triangular cluster mass bound](Lean/MathProofs/OrderValueClusterMass.lean)
  - [Exact base-strike separation](Lean/MathProofs/OrderValueBaseGrid.lean)
  - [Finite-dimensional extraction](Lean/MathProofs/OrderValueFiniteCoordinateCompact.lean)
  - [Scaled direction transfer](Lean/MathProofs/OrderValueDirectionSequenceMargin.lean)
  - [Bounded-neighborhood sharp witness](Lean/MathProofs/OrderValueNeighbourhoodWitness.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify with Lean 4

The Lean subdirectory includes Lean 4.22.0, pinned Mathlib manifest, and build entrypoint. No compiled proof objects are bundled. From this problem folder:

    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

All sources were kernel-checked in the exact published namespace. The final pass rebuilt 33 modules and revalidated 95 exact dependency-bound receipts. The --fresh flag independently rebuilds every source. Copied inputs are byte-identical to their shared canonical versions. [SHA-256 manifest](SOURCE.sha256) covers the paper and proof project. Run sha256sum -c SOURCE.sha256 to check integrity. This is AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
