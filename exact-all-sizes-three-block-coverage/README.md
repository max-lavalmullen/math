# The Exact Three-Block Pairwise-Independent Coverage Optimum at Every Finite Size

This paper determines the exact maximum normalized coverage for three equal blocks of every positive integer size under pairwise independence and marginal probability 1/3. It proves that the previous eventual formula is valid exactly from size 72 onward as a universal threshold: at size 71 the original rounding rule gives a strictly smaller value. The proof reduces a symmetric cubic residual on an integer cube to a linear-size test set. Twenty-one polynomial certificates cover all large sizes, and exact rational certificates cover all smaller sizes, with an attaining law on the actual membership bits. This is the fixed three-block family, not the global dimension-dependent worst-case correlation gap.

- [Read the paper (PDF)](Exact_All_Sizes_Three_Block_Coverage.pdf)
- [LaTeX source](Exact_All_Sizes_Three_Block_Coverage.tex)
- [Large-size exact certificate generator](polygen.py)
- [Small-size exact checker](small_all.py)
- [Previous-formula identity checker](prior_bridge.py)
- [Large-size certificate data](polynomials.json)
- [Small-size certificate data](small_data.json)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockGridAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 -m pip install sympy
    python3 polygen.py
    python3 small_all.py
    python3 prior_bridge.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The supplementary code checks exact rational polynomial and finite-grid certificates; the theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
