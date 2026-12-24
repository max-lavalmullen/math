# The First Symmetry-Breaking Cardinality in Hidden Random Order

For one arbitrary nonnegative integrable random offer and arbitrary deterministic sure offers, repeated lower sure values are extremal at every positive active cardinality from 1 through 41, but not at 42. The new exact constants for 20–41 close the gap between the earlier 1–19 classification and the previously certified 42-label counterexample. This does not claim an exact heterogeneous optimum at 42 or beyond, or cover several random offers.

- [Read the paper (PDF)](First_Symmetry_Breaking.pdf)
- [LaTeX source](First_Symmetry_Breaking.tex)
- [Independent rational arithmetic checker](verify_strong_certificates.py)
- [Self-contained Lean 4 source project](Lean/)
  - [First threshold theorem](Lean/MathProofs/OrderValueStrongAverage/FirstBreak.lean)
  - [Final statement audit](Lean/MathProofs/OrderValueStrongAverage/FirstBreakAudit.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_strong_certificates.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The independent certificate checker uses exact rational arithmetic and two independent conditional coefficient calculations for the count cuts. Lean pins 4.22.0 and Mathlib; no compiled objects are bundled. All 94 final statements passed the exact source closure and standard-axiom audit. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
