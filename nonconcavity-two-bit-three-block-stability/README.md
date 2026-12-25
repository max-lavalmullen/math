# Nonconcavity and the Complete Stability Profile for Three Blocks of Two Pairwise-Independent Bits

The scaled coverage deficit G = 72 Δ has feasible range [0,16/3], and the exact worst nearest-optimal-law TV distance is given by five affine pieces. Its slope increases at G=8/3, giving a strict midpoint nonconcavity gap of 1/216. All 80 signed dual certificates and matching endpoint witness laws are checked in Lean 4.

- [Read the paper (PDF)](Nonconcavity_Two_Bit_Three_Block_Stability.pdf)
- [LaTeX source](Nonconcavity_Two_Bit_Three_Block_Stability.tex)
- [Exact rational dual and endpoint witness certificates (JSON)](global-profile-l2-cert.json)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockGlobalTwoAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
