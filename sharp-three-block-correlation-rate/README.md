# The Sharp First-Order Improvement for Three-Block Pairwise-Independent Coverage

For three equal blocks of size ell and marginal 1/3, the pairwise-independent optimum satisfies V_ell = 19/27 + 49/(486 ell) + O(ell^−2), with the exact leading coefficient 49/486. An elementary cubic majorant bounds every membership law; a six-orbit mixture gives explicit matching first-order witnesses, and restriction transfers them to all integer block sizes. The corresponding reciprocal correction tends to 147/722. This resolves the sharp first-order behavior of the fixed-three-block construction, not the exact finite optimum or the sharp second-order correction. The block-coverage construction originates in Arjun Ramachandra (arXiv:2609.02659).

- [Read the paper (PDF)](Sharp_Three_Block_Correlation.pdf)
- [LaTeX source](Sharp_Three_Block_Correlation.tex)
- [Supplementary exact cubic certificate and finite witness checks](verify_three_sharp.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockThreeAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_three_sharp.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The supplementary checker uses exact rational arithmetic for all finite tests. It is not the proof. All named theorem statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
