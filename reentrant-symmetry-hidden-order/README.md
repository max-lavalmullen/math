# Reentrant Symmetry in the Sharp Price of Hidden Random Order

After the first symmetry-breaking cardinality (42 active lower sure labels), the repeated lower-value family becomes sharp again at each cardinality 43–46, then becomes strictly suboptimal again at 47–49. We determine all seven exact sharp heterogeneous constants in this interval for arbitrary nonnegative integrable laws and arbitrary extra inactive labels. Real two-point random laws approach each bound, and no positive-value panel attains it. The result does not resolve cardinalities above 49.

- [Read the paper (PDF)](Reentrant_Symmetry_Hidden_Order.pdf)
- [LaTeX source](Reentrant_Symmetry_Hidden_Order.tex)
- [Independent exact certificate verifier](verify_reentrant.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/OrderValueStrongAverage/ReentrantAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_reentrant.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The independent checker reconstructs each count-partition dual certificate and the shared grouped recurrence table. All 38 final statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
