# Sharp first-order finite-size correction for equal affine stopping stages

For k equal affine escaped-moment stages and two sure offers, the minimum hidden-order to revealed-order retention has the expansion rho_k = 1 - lambda* - gamma*/k + O(k^-2), with lambda* from the sharp diffuse limit and strictly positive algebraic gamma* approximately 0.0146393. The fixed diffuse-optimal normalized sure pair is an asymptotically sharp witness. For large k the optimum is attained and every pair at least as bad as the witness lies within O(1/k) of the diffuse optimum. An eventual exact grid optimizer has integer lower sure value and half-integer gap (unit affine shifts). This is a sharp first-order result for the compactified equal-shift subclass, not the unrestricted finite-order stopping problem.

- [Read the paper (PDF)](Sharp_Finite_Equal_Affine_Asymptotics.pdf)
- [LaTeX source](Sharp_Finite_Equal_Affine_Asymptotics.tex)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/CorrelationGapDiffuseSureEqualFinal.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)
- [Independent exact permutation and rational audit](Audit/equal-affine-exact.py)
- [Independent symbolic coefficient audit](Audit/equal-affine-symbolic.py)
- [Independent exact grid interpolation audit](Audit/equal-grid-exact.py)

## Verify

    sha256sum -c SOURCE.sha256
    python3 Audit/equal-affine-exact.py
    python3 Audit/equal-affine-symbolic.py
    python3 Audit/equal-grid-exact.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The symbolic audit requires SymPy. The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
