# The Sharp Minimum of Pairwise-Independent Three-Block Coverage

For three blocks of L pairwise-independent bits with common marginal 1/3, this paper gives the exact minimum expected coverage for every L, attaining sorted-count laws, and sharp asymptotic constants. In particular, if M_L denotes the minimum, L(19/27-M_L) tends to 8/81 from below; the uniform second-order error has optimal constant 32/243.

- [Read the paper (PDF)](Sharp_Minimum_Three_Block_Coverage.pdf)
- [LaTeX source](Sharp_Minimum_Three_Block_Coverage.tex)
- [Exact symbolic polynomial certificates](terminal-symbolic-cert.json)
- [Small-size search certificates](terminal-minimum-search.json)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockMinimumAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
