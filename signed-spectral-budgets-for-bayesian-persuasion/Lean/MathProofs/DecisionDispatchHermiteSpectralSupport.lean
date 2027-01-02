import MathProofs.DecisionDispatchHermiteEigen
namespace DecisionDispatch
open Matrix Finset
noncomputable section
/-- Eigenvectors of a Jacobi matrix with the same eigenvalue are
proportional, in an explicit coordinate-wise identity. -/
theorem hermite_eigen_proportional (m:ℕ) (hm:0<m) (v w:Fin m→ℝ) (x:ℝ)
    (hv:hermiteJacobi m *ᵥ v=x • v) (hw:hermiteJacobi m *ᵥ w=x • w)
    (j:Fin m):
    v ⟨0,hm⟩*w j=w ⟨0,hm⟩*v j:=by
  have A:=hermite_eigen_scaled_value m hm v x hv (j:ℕ) j.isLt.le
  have B:=hermite_eigen_scaled_value m hm w x hw (j:ℕ) j.isLt.le
  rw [hermiteEigenSeq,dif_pos j.isLt] at A B
  have N:Real.sqrt ((j:ℕ).factorial:ℝ)≠0:=by positivity
  apply mul_left_cancel₀ N
  linear_combination v ⟨0,hm⟩*B-w ⟨0,hm⟩*A
/-- For a Hermite Jacobi spectrum, the eigenvector weights at level zero
are strictly positive; its boundary polynomial vanishes at every node. -/
theorem hermite_spectral_positive_boundary (m:ℕ) (hm:0<m):
    let A:=hermiteJacobi m
    let hA:=hermite_jacobi_symmetric m
    let U:Matrix (Fin m) (Fin m) ℝ:=hA.eigenvectorUnitary
    (∀ j,0<(U ⟨0,hm⟩ j)^2)∧(∀ j,hermiteValue m (hA.eigenvalues j)=0):=by
  dsimp only
  let hA:=hermite_jacobi_symmetric m
  have E(j:Fin m):hermiteJacobi m *ᵥ (⇑(hA.eigenvectorBasis j))=
    (hA.eigenvalues j) • (⇑(hA.eigenvectorBasis j)):=hA.mulVec_eigenvectorBasis j
  have N(j:Fin m):(⇑(hA.eigenvectorBasis j):Fin m→ℝ)≠0:=by
    intro H
    apply hA.eigenvectorBasis.orthonormal.ne_zero j
    ext i
    exact congrFun H i
  constructor
  · intro j
    have V:=hermite_eigen_first_nonzero m hm (⇑(hA.eigenvectorBasis j)) _ (E j) (N j)
    simpa using sq_pos_of_ne_zero V
  · intro j
    exact hermite_eigen_boundary m hm (⇑(hA.eigenvectorBasis j)) _ (E j) (N j)
/-- The indexed squared spectral supports of successive Jacobi
truncations do not intersect. -/
theorem hermite_spectral_squared_disjoint (m:ℕ) (hm:0<m) (i:Fin m) (j:Fin (m+1)):
    ((hermite_jacobi_symmetric m).eigenvalues i)^2≠
      ((hermite_jacobi_symmetric (m+1)).eigenvalues j)^2:=by
  exact hermite_value_no_squared_common m _ _
    ((hermite_spectral_positive_boundary m hm).2 i)
    ((hermite_spectral_positive_boundary (m+1) (by omega)).2 j)
#print axioms hermite_eigen_proportional
#print axioms hermite_spectral_positive_boundary
#print axioms hermite_spectral_squared_disjoint
end
end DecisionDispatch
