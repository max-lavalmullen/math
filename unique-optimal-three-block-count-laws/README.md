# Unique Optimal Count Laws for Three-Block Pairwise-Independent Coverage, Except at Size Twelve

For three equal blocks with pairwise-independent membership and all marginals 1/3, the distribution of the sorted selected counts in an optimal law is unique for every positive integer block size except 12. At size 12, the full family is a single explicit segment supported on five count patterns, parametrized by full-count mass t in [1/81, 2/153]. Both endpoints, and hence the whole segment, are realized by actual pairwise-independent bit laws. This is a theorem about sorted count distributions, not uniqueness of full membership laws.

- [Read the paper (PDF)](Unique_Optimal_Three_Block_Count_Laws.pdf)
- [LaTeX source](Unique_Optimal_Three_Block_Count_Laws.tex)
- [Independent exact certificate checker](zero_check.py)
- [Large-size certificate data](polynomials.json)
- [Small-size certificate data](small_data.json)
- [Finite zero sets](small_zeros.json)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockCountAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 -m pip install sympy
    python3 zero_check.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The supplementary code checks exact rational polynomial and finite-grid certificates; the theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
