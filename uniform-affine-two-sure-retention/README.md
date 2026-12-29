# A Uniform Random-Order Retention Bound for Arbitrarily Many Affine Stages and Two Sure Stages

For an arbitrary finite collection of nonnegative affine stages and two sure stages, with positive total affine mass, hidden-order optimal stopping retains strictly more than 4000/4173 of the revealed-order stopping value (about 95.8543%). The proof uses a 519-cell exact rational certificate and is independent of panel size. A quantitative finite-law bridge proves that two sure offers plus independent rare two-point offers, with total spike probability at most 1/1200, strictly beat the earlier sharp three-offer constant. This is not a sharp bound for the affine class or a solution of unrestricted four-offer stopping.

- [Read the paper (PDF)](Uniform_Affine_Two_Sure_Retention_Bound.pdf)
- [LaTeX source](Uniform_Affine_Two_Sure_Retention_Bound.tex)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapTwoSureAffineFinalAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)
- [Independent rational certificate checks](Audit/strong-monotone-audit.py)
- [Independent supporting-line checks](Audit/strong-monotone-line-audit.py)

## Verify

    sha256sum -c SOURCE.sha256
    python3 Audit/strong-monotone-audit.py
    python3 Audit/strong-monotone-line-audit.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
