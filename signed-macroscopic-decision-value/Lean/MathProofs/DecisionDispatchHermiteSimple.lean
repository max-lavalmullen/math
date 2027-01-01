import MathProofs.DecisionDispatchHermiteSpectralSupport
namespace DecisionDispatch
open Matrix Finset
noncomputable section
/-- Every eigenvalue of an irreducible Hermite Jacobi matrix is simple. -/
theorem hermite_spectrum_injective (m:ℕ) (hm:0<m):
    Function.Injective (hermite_jacobi_symmetric m).eigenvalues:=by
  let hA:=hermite_jacobi_symmetric m
  let B:=hA.eigenvectorBasis
  intro i j h
  by_contra ne
  have E(k:Fin m):hermiteJacobi m *ᵥ (⇑(B k))=
    (hA.eigenvalues k) • (⇑(B k)):=hA.mulVec_eigenvectorBasis k
  have H:=E j
  change hA.eigenvalues i=hA.eigenvalues j at h
  rw [←h] at H
  have P:=hermite_eigen_proportional m hm (⇑(B i)) (⇑(B j)) _ (E i) H
  have Q:(B i ⟨0,hm⟩) • B j=(B j ⟨0,hm⟩) • B i:=by
    ext k
    exact P k
  have O:=B.orthonormal.inner_eq_zero ne
  have I:inner ℝ (B i) (B i)=1:=by simpa only [if_true] using (orthonormal_iff_ite.mp B.orthonormal) i i
  have Z:=congrArg (fun v:EuclideanSpace ℝ (Fin m)=>inner ℝ (B i) v) Q
  dsimp only at Z
  rw [inner_smul_right,inner_smul_right,O,I,mul_zero,mul_one] at Z
  have N:((B j) ⟨0,hm⟩)≠0:=by
    apply hermite_eigen_first_nonzero m hm (⇑(B j)) _ (E j)
    intro V
    apply B.orthonormal.ne_zero j
    ext k;exact congrFun V k
  exact N Z.symm
#print axioms hermite_spectrum_injective
end
end DecisionDispatch
