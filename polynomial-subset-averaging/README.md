# Polynomial-Size Subset Averaging Certificates for Hidden Random Order

An exact polynomial-size rational certificate system for one arbitrary nonnegative integrable random offer and arbitrary deterministic sure offers. This establishes sharp retention constants at every active lower cardinality from 5 through 19, with matching actual two-point laws.

- [Read the paper (PDF)](Polynomial_Subset_Averaging.pdf)
- [LaTeX source](Polynomial_Subset_Averaging.tex)
- [Independent exact rational verifier](verify_certificate.py)
- [Self-contained Lean 4 source project](Lean/)
  - [Final statement audit](Lean/MathProofs/OrderValueActiveCounts/AverageAudit.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_certificate.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The independent certificate checker uses exact rational arithmetic and requires no third-party packages. Lean is pinned to 4.22.0 and Mathlib; no compiled objects are bundled. All 60 final statements passed canonical exact source replay and the standard-axiom audit. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
