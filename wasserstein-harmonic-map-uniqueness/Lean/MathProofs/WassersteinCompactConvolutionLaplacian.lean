import MathProofs.WassersteinDistributionalLaplace
import MathProofs.WassersteinRadialKernelSupport

/-! Differentiation of the actual compact convolution through its
Laplacian, and invariance of the test Laplacian under point reflection. -/
open MeasureTheory Set Filter InnerProductSpace ContinuousLinearMap
open scoped ContDiff Topology Convolution InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "K" => (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)

set_option maxHeartbeats 650000 in
theorem compact_convolution_fderiv {f g : E → ℝ} (hg : LocallyIntegrable g ℒ)
    (sm : ContDiff ℝ ∞ f) (cp : HasCompactSupport f) (x z : E) :
    fderiv ℝ (g ⋆[K,ℒ] f) x z = (g ⋆[K,ℒ] (fun y ↦ fderiv ℝ f y z)) x := by
  rw [(cp.hasFDerivAt_convolution_right K hg (sm.of_le (by simp)) x).fderiv]
  have hi : Integrable (fun y ↦ ((K).precompR E) (g y) (fderiv ℝ f (x-y))) ℒ :=
    (cp.fderiv ℝ).convolutionExists_right ((K).precompR E) hg
      (sm.continuous_fderiv (by simp)) x
  change ((ContinuousLinearMap.apply ℝ ℝ z)
    (∫ y, ((K).precompR E) (g y) (fderiv ℝ f (x-y)))) = _
  rw [← (ContinuousLinearMap.apply ℝ ℝ z).integral_comp_comm hi]
  rfl

theorem compact_convolution_laplacian {f g : E → ℝ} (hg : LocallyIntegrable g ℒ)
    (sm : ContDiff ℝ ∞ f) (cp : HasCompactSupport f) (x : E) :
    Δ (g ⋆[K,ℒ] f) x = ∫ y, g y * Δ f (x-y) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let η (i : Fin d) := fun y : E ↦ fderiv ℝ f y (e i)
  have smη (i : Fin d) : ContDiff ℝ ∞ (η i) :=
    (sm.contDiff_fderiv_apply (show (∞:WithTop ℕ∞)+1 ≤ ∞ by rfl)).comp
      (contDiff_id.prodMk contDiff_const)
  have cη (i : Fin d) : HasCompactSupport (η i) := cp.fderiv_apply ℝ _
  have smc : ContDiff ℝ 2 (g ⋆[K,ℒ] f) :=
    contDiff_infty.mp (cp.contDiff_convolution_right K hg sm) 2
  have rewriteTwo {h : E → ℝ} (hs : ContDiff ℝ 2 h) (y : E) (i : Fin d) :
      iteratedFDeriv ℝ 2 h y ![e i,e i] = fderiv ℝ (fun z ↦ fderiv ℝ h z (e i)) y (e i) := by
    rw [iteratedFDeriv_two_apply]
    let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e i)
    have D : DifferentiableAt ℝ (fderiv ℝ h) y :=
      (hs.contDiffAt.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by norm_num)
    change _ = fderiv ℝ (L ∘ fderiv ℝ h) y (e i)
    rw [fderiv_comp y L.differentiableAt D,L.fderiv,ContinuousLinearMap.comp_apply]
    rfl
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  have I (i : Fin d) : Integrable (fun y ↦ g y * iteratedFDeriv ℝ 2 f (x-y) ![e i,e i]) ℒ := by
    simp_rw [rewriteTwo (contDiff_infty.mp sm 2)]
    exact ((cη i).fderiv_apply ℝ (e i)).convolutionExists_right K hg
      (((smη i).continuous_fderiv (by simp)).clm_apply continuous_const) x
  simp_rw [Finset.mul_sum,integral_finset_sum _ (fun i _ ↦ I i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [rewriteTwo smc]
  have Z : (fun y ↦ fderiv ℝ (g ⋆[K,ℒ] f) y (e i)) = g ⋆[K,ℒ] (η i) :=
    funext (fun y ↦ compact_convolution_fderiv hg sm cp y (e i))
  rw [Z,compact_convolution_fderiv hg (smη i) (cη i)]
  simp_rw [rewriteTwo (contDiff_infty.mp sm 2)]
  rfl

theorem laplacian_reflected_test {f : E → ℝ} (sm : ContDiff ℝ 2 f) (c y : E) :
    Δ (fun z ↦ f (c-z)) y = Δ f (c-y) := by
  let A : E →L[ℝ] E := -(ContinuousLinearMap.id ℝ E)
  let h : E → ℝ := fun z ↦ f (z+c)
  have hs : ContDiff ℝ 2 h := sm.comp (contDiff_id.add contDiff_const)
  have C : (fun z ↦ f (c-z)) = h ∘ A := by
    funext z
    simp [h,A,sub_eq_add_neg,add_comm]
  rw [C]
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  apply Finset.sum_congr rfl
  intro i _
  rw [A.iteratedFDeriv_comp_right hs y (by norm_num : (2:WithTop ℕ∞) ≤ 2)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,A,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.id_apply,h,iteratedFDeriv_comp_add_right,← sub_eq_add_neg]
  have q : (fun j : Fin 2 ↦ - (![e i,e i] j)) = fun j ↦ (-1:ℝ) • ![e i,e i] j := by
    funext j
    simp
  rw [q,ContinuousMultilinearMap.map_smul_univ]
  simp [Fin.prod_univ_two,sub_eq_add_neg,add_comm]

#print axioms compact_convolution_fderiv
#print axioms compact_convolution_laplacian
#print axioms laplacian_reflected_test
end
end WassersteinHarmonicMapUniqueness
