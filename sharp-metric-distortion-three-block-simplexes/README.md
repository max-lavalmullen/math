# Homothetic Moment Simplexes and Their Sharp Total-Variation Distortion

For five open cells and two associated knots of the three-block sharp minimum-stability profile, the entire simplex metric is homothetic and its sharp upper and lower total-variation distortion constants and every equality pair are classified. Three additional cells have singleton sharp fibers. The largest condition number among these cells is 974/5. This is a fixed three-block geometry result, not a classification of all sharp fibers.

- [Read the paper (PDF)](Sharp_Distortion_Private_Moment_Simplexes.pdf)
- [LaTeX source](Sharp_Distortion_Private_Moment_Simplexes.tex)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapBlockPrivateSimplexMetricExtensionAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)
- [Independent rational audit](Audit/audit.py)

## Verify

    sha256sum -c SOURCE.sha256
    python3 Audit/audit.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
