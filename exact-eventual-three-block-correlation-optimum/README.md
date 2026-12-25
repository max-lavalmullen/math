# The Exact Eventual Finite Optimum for Three-Block Pairwise-Independent Coverage

For three equal blocks of size L and marginal probability 1/3, the exact maximal pairwise-independent normalized coverage is V_L = 19/27 + 49/(486 L) − (k + 2g/3)/L² for all sufficiently large integers L. The rational interpolation coefficients are explicit on 21 residue classes; a four-orbit actual membership law attains the upper bound. The threshold is existential, not an asserted value of 72. This is the exact finite optimum of the fixed three-block family, not the general dimension-dependent worst-case correlation gap. Block coverage construction: Arjun Ramachandra (arXiv:2609.02659).

- [Read the paper (PDF)](Exact_Eventual_Three_Block_Correlation.pdf)
- [LaTeX source](Exact_Eventual_Three_Block_Correlation.tex)
- [Supplementary exact primal and dual enumeration](verify_exact.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockThreeExactAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_exact.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The supplementary checker uses exact rational arithmetic for all finite tests. It is not the proof. All named theorem statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
