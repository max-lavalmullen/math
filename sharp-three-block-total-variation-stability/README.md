# Sharp Total-Variation Stability of Optimal Three-Block Pairwise-Independent Coverage

The exact sharp constant bounding the distance of a feasible sorted-count law to the entire optimal set by its coverage deficit is determined for every positive integer block size. The constant is attained by actual pairwise-independent membership laws. At size 1 it is 4; at size 12, where the optimal set is a segment, it is 29744/7. The eventual constants have 21 residue-dependent quadratic limits, with extremes 648/23 and 810. The distance is on sorted count laws, not full membership distributions.

- [Read the paper (PDF)](Sharp_Stability_Three_Block_Coverage.pdf)
- [LaTeX source](Sharp_Stability_Three_Block_Coverage.tex)
- [Size-twelve exact certificate checker](verify-exception.py)
- [Size-twelve certificate data](exception-stability-pairs.json)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockSharpStabilityAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify-exception.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The supplementary code checks rational dual certificates and the matching exceptional witness. The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
