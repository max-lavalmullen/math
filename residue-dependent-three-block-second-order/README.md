# The Residue-Dependent Sharp Second-Order Correction for Three-Block Pairwise-Independent Coverage

For three equal blocks of size ell and marginal 1/3, the pairwise-independent optimum is V_ell = 19/27 + 49/(486 ell) − c_(ell mod 3)/ell^2 + o(ell^−2), with exact residue-specific coefficients (343/11664, 893/11664, 89/972). The universal perturbed dual holds for all admissible membership laws, and explicit integer-count orbit mixtures are matching actual pairwise-independent witnesses. This resolves the second-order correction for this fixed coverage family, not the exact finite optimum. The block-coverage construction originates in Arjun Ramachandra (arXiv:2609.02659).

- [Read the paper (PDF)](Second_Order_Three_Block_Correlation.pdf)
- [LaTeX source](Second_Order_Three_Block_Correlation.tex)
- [Supplementary exact lattice envelopes and finite witness checks](verify_second.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockThreeSecondAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_second.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The supplementary checker uses exact rational arithmetic for all finite tests. It is not the proof. All named theorem statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
