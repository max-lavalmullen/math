import MathProofs.DecisionDispatchHermiteSquaredMixture
namespace DecisionDispatch
open Finset
noncomputable section
def mixedEigenvalue (s:ℕ):Fin s ⊕ Fin (s+1)→ℝ:=
  Sum.elim (hermite_jacobi_symmetric s).eigenvalues (hermite_jacobi_symmetric (s+1)).eigenvalues
theorem mixed_node_square (s:ℕ) (i:Fin s ⊕ Fin (s+1)):
    mixedNode s i=(mixedEigenvalue s i)^2:=by cases i <;> rfl
theorem mixed_eigenvalue_injective (s:ℕ) (hs:0<s):
    Function.Injective (mixedEigenvalue s):=by
  intro i j h
  cases i with
  | inl i=>
    cases j with
    | inl j=>exact congrArg Sum.inl (hermite_spectrum_injective s hs h)
    | inr j=>
      exfalso
      apply hermite_spectral_squared_disjoint s hs i j
      exact congrArg (fun x:ℝ=>x^2) h
  | inr i=>
    cases j with
    | inr j=>exact congrArg Sum.inr (hermite_spectrum_injective (s+1) (by omega) h)
    | inl j=>
      exfalso
      apply hermite_spectral_squared_disjoint s hs j i
      exact congrArg (fun x:ℝ=>x^2) h.symm
/-- The squared spectral union has at least s+1 distinct nodes because
the signed eigenvalues are all distinct and each square has at most two
preimages. No assumption about the exact number of symmetric pairs. -/
theorem mixed_distinct_nodes (s:ℕ) (hs:0<s):
    s+1≤(univ.image (mixedNode s)).card:=by
  classical
  let S:=univ.image (mixedNode s)
  let f:(Fin s ⊕ Fin (s+1))→(↥S × Bool):=fun i=>
    (⟨mixedNode s i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩,decide (0≤mixedEigenvalue s i))
  have inj:Function.Injective f:=by
    intro i j h
    apply mixed_eigenvalue_injective s hs
    have E:=congrArg (fun a:↥S × Bool=>(a.1:ℝ)) h
    change mixedNode s i=mixedNode s j at E
    rw [mixed_node_square,mixed_node_square] at E
    have H:=congrArg Prod.snd h
    change decide (0≤mixedEigenvalue s i)=decide (0≤mixedEigenvalue s j) at H
    have EE:(0≤mixedEigenvalue s i)↔0≤mixedEigenvalue s j:=by simpa using H
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp E with eq|neg
    · exact eq
    · by_cases Z:0≤mixedEigenvalue s i
      · have Q:=EE.mp Z;linarith
      · have Q:=mt EE.mpr Z;push_neg at Z Q;linarith
  have H:=Fintype.card_le_of_injective f inj
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] at H
  change s+1≤S.card
  omega
#print axioms mixed_node_square
#print axioms mixed_eigenvalue_injective
#print axioms mixed_distinct_nodes
end
end DecisionDispatch
