# Sharp Stability along a Moving Extremal Shoulder in Random-Order Stopping

The first three nonnegative integrable independent offers may vary arbitrarily with fourth mean epsilon, provided their stage functions differ by O(epsilon) on [0,5] from a moving point of the one-parameter shoulder. Its parameter may approach the extremizer at ANY rate, not only O(epsilon). The fourth law is unrestricted beyond its mean. The sharp ratio slope is approximately 0.01581354. This rules out bounded transverse perturbations of the moving shoulder, not the global four-offer problem.

- [Read the paper (PDF)](Moving_Shoulder_Stability.pdf)
- [LaTeX source](Moving_Shoulder_Stability.tex)
- [Lean 4 source project](Lean/) — all 145 repository-local source dependencies.
  - [Exact final statement audits](Lean/MathProofs/OrderValueMovingShoulderAudit.lean)
  - [Main arbitrary-law theorem](Lean/MathProofs/OrderValueMovingNeighborhoodResult.lean)
  - [Labelled knot compactification](Lean/MathProofs/OrderValueLabelledKnot.lean)
  - [Triangular cluster mass bound](Lean/MathProofs/OrderValueClusterMass.lean)
  - [Exact base-strike separation](Lean/MathProofs/OrderValueMovingBase.lean)
  - [Finite-dimensional extraction](Lean/MathProofs/OrderValueFiniteCoordinateCompact.lean)
  - [Moving-baseline difference quotients](Lean/MathProofs/OrderValueCenteredJet.lean)
  - [Complete centred stage recursion](Lean/MathProofs/OrderValueMovingJetTable.lean)
  - [Sharp moving-family margin](Lean/MathProofs/OrderValueMovingModelMargin.lean)
  - [Bounded-neighborhood sharp witness](Lean/MathProofs/OrderValueNeighbourhoodWitness.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify with Lean 4

The Lean subdirectory includes Lean 4.22.0, pinned Mathlib manifest, and build entrypoint. No compiled proof objects are bundled. From this problem folder:

    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

All sources were kernel-checked in the exact published namespace. The final pass rebuilt 17 modules and revalidated 128 exact dependency-bound receipts. The --fresh flag independently rebuilds every source. Copied inputs are byte-identical to their shared canonical versions. [SHA-256 manifest](SOURCE.sha256) covers the paper and proof project. Run sha256sum -c SOURCE.sha256 to check integrity. This is AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
