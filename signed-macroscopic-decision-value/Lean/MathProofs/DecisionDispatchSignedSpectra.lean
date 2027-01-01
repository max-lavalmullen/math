import MathProofs.DecisionDispatchHermiteSquaredMixture
namespace DecisionDispatch
open Matrix Finset
noncomputable section
theorem spectral_signed_moments (m:ℕ) (hm:0<m) (j:ℕ):
    (∑ i,spectralWeight m hm i*((hermite_jacobi_symmetric m).eigenvalues i)^j)=(hermiteWalk m j 0:ℝ):=by
  let A:=hermiteJacobi m
  let hA:=hermite_jacobi_symmetric m
  let U:Matrix (Fin m) (Fin m) ℝ:=hA.eigenvectorUnitary
  let ev:=hA.eigenvalues
  let D:Matrix (Fin m) (Fin m) ℝ:=diagonal ev
  have US:U*star U=1:=unitary.coe_mul_star_self hA.eigenvectorUnitary
  have SU:star U*U=1:=unitary.coe_star_mul_self hA.eigenvectorUnitary
  have E:A=U*D*star U:=by simpa [U,D,ev,Function.comp_def] using hA.spectral_theorem
  have P(p:ℕ):A^p=U*D^p*star U:=by
    induction p with
    | zero=>simp [US]
    | succ p ih=>
      rw [pow_succ,pow_succ,ih,E]
      calc
        _ = U*D^p*(star U*U)*D*star U:=by noncomm_ring
        _ = _:=by rw [SU,mul_one];noncomm_ring
  have Q:((A^j) ⟨0,hm⟩ ⟨0,hm⟩)=∑ i,spectralWeight m hm i*((hermite_jacobi_symmetric m).eigenvalues i)^j:=by
    rw [P]
    unfold D
    rw [diagonal_pow,Matrix.mul_apply]
    apply sum_congr rfl
    intro i _
    rw [mul_diagonal,Matrix.star_apply,star_trivial]
    unfold spectralWeight
    simp only [Pi.pow_apply]
    change U ⟨0,hm⟩ i*ev i^j*U ⟨0,hm⟩ i=U ⟨0,hm⟩ i^2*ev i^j
    ring
  rw [←Q,hermite_matrix_walk m hm j ⟨0,hm⟩]
  simp

theorem spectral_signed_disjoint_two (m:ℕ) (hm:0<m) (i:Fin m) (j:Fin (m+2))
    (nz:(hermite_jacobi_symmetric (m+2)).eigenvalues j≠0):
    (hermite_jacobi_symmetric m).eigenvalues i≠(hermite_jacobi_symmetric (m+2)).eigenvalues j:=by
  intro E
  let x:ℝ:=(hermite_jacobi_symmetric (m+2)).eigenvalues j
  have A:hermiteValue m x=0:=by
    dsimp [x];rw [←E];exact (hermite_spectral_positive_boundary m hm).2 i
  have B:hermiteValue (m+2) x=0:=(hermite_spectral_positive_boundary (m+2) (by omega)).2 j
  rw [hermite_value_recurrence,A,mul_zero,sub_zero] at B
  exact hermite_value_no_common m x ⟨A,(mul_eq_zero.mp B).resolve_left nz⟩
/-- A third spectral block has at least one nonzero node outside the
first two blocks; this supplies the additional independent interpolation
coordinate required at odd order. -/
theorem spectral_third_extra_node (s:ℕ) (hs:0<s):
    ∃ j:Fin (s+2), (hermite_jacobi_symmetric (s+2)).eigenvalues j≠0 ∧
      (∀ i:Fin s,(hermite_jacobi_symmetric s).eigenvalues i≠(hermite_jacobi_symmetric (s+2)).eigenvalues j)∧
      (∀ i:Fin (s+1),(hermite_jacobi_symmetric (s+1)).eigenvalues i≠(hermite_jacobi_symmetric (s+2)).eigenvalues j):=by
  have ex:∃ j:Fin (s+2),(hermite_jacobi_symmetric (s+2)).eigenvalues j≠0:=by
    by_contra! H
    have inj:=hermite_spectrum_injective (s+2) (by omega)
    have E: (⟨0,by omega⟩:Fin (s+2))=⟨1,by omega⟩:=inj (by rw [H,H])
    have Z:=congrArg Fin.val E
    simp at Z
  obtain ⟨j,nz⟩:=ex
  refine ⟨j,nz,fun i=>spectral_signed_disjoint_two s hs i j nz,?_⟩
  intro i E
  exact hermite_spectral_squared_disjoint (s+1) (by omega) i j (by rw [E])
#print axioms spectral_signed_moments
#print axioms spectral_signed_disjoint_two
#print axioms spectral_third_extra_node
end
end DecisionDispatch
