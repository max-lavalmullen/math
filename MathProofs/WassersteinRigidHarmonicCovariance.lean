import MathProofs.WassersteinFundamentalPotential

/-! Euclidean rigid-coordinate invariance at the classical Green level.
The Laplacian proof is exact, by summing the Hessian in the rotated
orthonormal basis, and does not require globally smooth functions. -/
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem laplacian_comp_linear_isometry_equiv (T : E ≃ₗᵢ[ℝ] E) (f : E → ℝ) (x : E) :
    Δ (f ∘ T) x = Δ f (T x) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let L := T.toContinuousLinearEquiv
  have h := L.iteratedFDerivWithin_comp_right f (s := (univ : Set E)) uniqueDiffOn_univ
    (mem_univ (L x)) 2
  rw [preimage_univ,iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at h
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ T) e,
    laplacian_eq_iteratedFDeriv_orthonormalBasis f (e.map T)]
  simp only
  apply Finset.sum_congr rfl
  intro i _
  change iteratedFDeriv ℝ 2 (f ∘ L) x ![e i,e i] = _
  rw [h,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;> simp [L,e]

theorem laplacian_comp_rigid_motion (T : E ≃ₗᵢ[ℝ] E) (a : E) (f : E → ℝ) (x : E) :
    Δ (fun y => f (T y+a)) x = Δ f (T x+a) := by
  let g (y : E) := f (y-(-a))
  have H := (laplacian_comp_linear_isometry_equiv T g x).trans
    (laplacian_translated_test f (-a) (T x))
  simpa only [g,Function.comp_apply,sub_neg_eq_add] using H

theorem harmonicAt_comp_rigid_motion (T : E ≃ₗᵢ[ℝ] E) (a : E) {f : E → ℝ} {x : E}
    (h : HarmonicAt f (T x+a)) : HarmonicAt (fun y => f (T y+a)) x := by
  let A (y : E) := T y+a
  have Ac : ContDiff ℝ 2 A := T.toContinuousLinearEquiv.contDiff.add contDiff_const
  refine ⟨h.1.comp x Ac.contDiffAt,?_⟩
  have e := (Ac.continuous.continuousAt (x:=x)).tendsto.eventually h.2
  exact e.mono (fun y hy => (laplacian_comp_rigid_motion T a f y).trans hy)

theorem sourceFundamentalPotential_rigid (T : E ≃ₗᵢ[ℝ] E) (a x z : E) :
    sourceFundamentalPotential (T z+a) (T x+a) = sourceFundamentalPotential z x := by
  unfold sourceFundamentalPotential
  rw [add_sub_add_right_eq_sub,← map_sub,T.norm_map]

#print axioms laplacian_comp_rigid_motion
#print axioms harmonicAt_comp_rigid_motion
#print axioms sourceFundamentalPotential_rigid
end
end WassersteinHarmonicMapUniqueness
