# Rigidity of the Sharp Three-Block Pairwise-Independent Coverage Stability Bound

The sharp stability equality cases are classified for every block size. For all L≥2 except 12, the unique maximizing off-contact count type gives a one-dimensional segment whose points are realized by actual pairwise-independent membership laws. At L=12 the sharp equality laws instead form an explicit two-dimensional polygon with six count types. At L=1 all feasible laws attain equality. Quantitative penalties bound off-support mass; these are not claimed to be sharp secondary constants.

- [Read the paper (PDF)](Rigidity_Sharp_Three_Block_Stability.pdf)
- [LaTeX source](Rigidity_Sharp_Three_Block_Stability.tex)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockSharpAttainerAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
