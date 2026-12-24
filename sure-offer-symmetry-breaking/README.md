# Symmetry Breaking in the Price of Hidden Random Order

An exact 44-offer panel with 42 active lower sure labels (11 of value 127/125 and 31 of value 1), a highest sure offer of 17/9, and one two-point law (10000 with probability 1/10000, otherwise zero) has retention 542741395021733729/546792327166403948, strictly below 36578/36851, the sharp retention for the entire repeated-lower finite-law family at that cardinality. The labelled-to-count recurrence reduction is exact and the independent hypergeometric calculation agrees. This falsifies equal-lower-offer extremality, not a sharp bound for the full heterogeneous family or a claim that 42 is the first such cardinality.

- [Read the paper (PDF)](Sure_Offer_Symmetry_Breaking.pdf)
- [LaTeX source](Sure_Offer_Symmetry_Breaking.tex)
- [Lean 4 source project](Lean/) — all 66 exact repository-local dependencies.
  - [Exact final statement audits](Lean/MathProofs/OrderValueSureSymmetry/Audit.lean)
  - [Labelled-to-grouped recurrence theorem](Lean/MathProofs/OrderValueSureSymmetry/GroupedRecurrences.lean)
  - [384-state rational certificate](Lean/MathProofs/OrderValueSureSymmetry/Group42Table.lean)
  - [Actual finite law and repeated-family comparison](Lean/MathProofs/OrderValueSureSymmetry/Group42Actual.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)
- [Exact table data](certificate.json) · [Independent arithmetic checker](verify_certificate.py)

## Verify

    python3 verify_certificate.py
    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The Lean project pins Lean 4.22.0 and Mathlib, with no bundled compiled objects. Source copies exactly match canonical shared sources. Main claims passed the exact source closure, final statement and standard-axiom audit. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
