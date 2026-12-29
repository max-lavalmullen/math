# Sharp diffuse hidden-order stopping with two sure offers

For any nonnegative affine partition of total shift s>0 with largest shift epsilon, the hidden-order to revealed-order retention ratio differs from its diffuse limit by at most 2 sqrt(epsilon/s), uniformly over nonnegative sure sizes. The sharp limiting worst-case retention is 1-lambda*, approximately 98.53220483709%, with lambda* the unique root of the specified algebraic equation in (0.01467, 0.01468). The normalized optimizing sure pair is uniquely determined. Both a universal finite-panel lower estimate and a matching finite-panel witness estimate are verified in Lean. This is an exact diffuse limit for a compactified subclass, not the unrestricted finite-order stopping problem or a sharp finite-k formula.

- [Read the paper (PDF)](Sharp_Diffuse_Two_Sure_Mesh_Limit.pdf)
- [LaTeX source](Sharp_Diffuse_Two_Sure_Mesh_Limit.tex)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapDiffuseSureMeshFinal.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)
- [Independent exact Bernstein audit](Audit/diffuse-two-sure-independent.py)
- [Independent root interval audit](Audit/diffuse-two-sure-main.py)
- [Independent finite mesh tests](Audit/mesh-rational-audit.py)

## Verify

    sha256sum -c SOURCE.sha256
    python3 Audit/diffuse-two-sure-independent.py
    python3 Audit/diffuse-two-sure-main.py
    python3 Audit/mesh-rational-audit.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The Python Bernstein audit requires SymPy. The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
