# A Nonasymptotic and Uniform Pairwise-Independent Correlation Bound for Block Coverage

For a normalized block-coverage instance with m blocks of size ell and common marginal p, every pairwise-independent distribution has expected coverage within (m−1)p(1−p)/(2ell) of the product-law value. At p=1/m the unrestricted optimum is one. The explicit dimension-dependent bound approaches the known limiting correlation gap at O(n^−1/2); every admissible law converges uniformly when both block dimensions diverge. The asymptotic extremal construction and limit are due to Arjun Ramachandra (arXiv:2609.02659); the finite uniform estimate is the contribution, not an exact finite optimum or a new asymptotic limit.

- [Read the paper (PDF)](Finite_Block_Correlation_Rate.pdf)
- [LaTeX source](Finite_Block_Correlation_Rate.tex)
- [Supplementary exact occupancy and feature-count checks](verify_block_rate.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_block_rate.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The supplementary checker uses exact rational arithmetic for all finite tests. It is not the proof. All named theorem statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
