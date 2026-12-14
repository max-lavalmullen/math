import MathProofs.WassersteinExpandingCutoff
import MathProofs.WassersteinRadialKernelSupport
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A boundary cap test with compact support and exact Laplacian
dilation. Its L¹ second-derivative cost scales as r^(n-2). -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {n : ℕ}
local notation "E" => SourceEuclidean n
local notation "ℒ" => (volume : Measure E)

def capSmoothTest (y : E) (r : ℝ) (x : E) : ℝ := expandingTargetCutoff E r (x-y)

theorem capSmoothTest_smooth (y : E) (r : ℝ) : ContDiff ℝ ∞ (capSmoothTest y r) :=
  (expandingTargetCutoff_smooth E r).comp (contDiff_id.sub contDiff_const)

theorem capSmoothTest_compact (y : E) {r : ℝ} (hr : 0 < r) : HasCompactSupport (capSmoothTest y r) :=
  (expandingTargetCutoff_compact E hr.ne').comp_homeomorph (Homeomorph.addRight (-y))

theorem capSmoothTest_tsupport (y : E) {r : ℝ} (hr : 0 < r) :
    tsupport (capSmoothTest y r) ⊆ closedBall y (2*r) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have H : r⁻¹ • (x-y) ∈ Function.support (targetUnitBump E) := hx
  rw [(targetUnitBump E).support_eq] at H
  have N : ‖r⁻¹ • (x-y)‖ < (2:ℝ) := by
    simpa only [mem_ball,dist_zero_right,targetUnitBump] using H
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_eq_div,
    div_lt_iff₀ hr] at N
  rw [mem_closedBall,dist_eq_norm]
  exact N.le

theorem capSmoothTest_nonneg (y : E) (r : ℝ) (x : E) : 0 ≤ capSmoothTest y r x :=
  expandingTargetCutoff_atLeastZero E r _

theorem capSmoothTest_le_one (y : E) (r : ℝ) (x : E) : capSmoothTest y r x ≤ 1 :=
  expandingTargetCutoff_atMostOne E r _

theorem capSmoothTest_one (y : E) {r : ℝ} (hr : 0 < r) {x : E} (h : x ∈ closedBall y r) :
    capSmoothTest y r x = 1 :=
  expandingTargetCutoff_one E hr (by simpa only [mem_closedBall,dist_eq_norm] using h)

theorem laplacian_comp_real_dilation {f : E → ℝ} (hf : ContDiff ℝ 2 f) (a : ℝ) (x : E) :
    Δ (fun y ↦ f (a • y)) x = a^2 * Δ f (a • x) := by
  let L : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  change Δ (f ∘ L) x = _
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [L.iteratedFDeriv_comp_right hf x (by norm_num : (2:WithTop ℕ∞) ≤ 2)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have H : (fun j : Fin 2 ↦ L (![e i,e i] j)) = fun j ↦ a • (![e i,e i] j) := rfl
  rw [H,ContinuousMultilinearMap.map_smul_univ]
  simp [L,pow_two]

theorem capSmoothTest_laplacian (y : E) (r : ℝ) (x : E) :
    Δ (capSmoothTest y r) x = (r⁻¹)^2 * Δ (⇑(targetUnitBump E)) (r⁻¹ • (x-y)) := by
  let g (v : E) := targetUnitBump E (r⁻¹ • v)
  exact (laplacian_translated_test g y x).trans
    (laplacian_comp_real_dilation (f:=⇑(targetUnitBump E)) (targetUnitBump E).contDiff r⁻¹ (x-y))

set_option maxHeartbeats 900000 in
theorem smooth_laplacian_compact {f : E → ℝ} (fc : HasCompactSupport f) :
    HasCompactSupport (Δ f) := by
  apply fc.isCompact.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  apply hx
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have e : iteratedFDeriv ℝ 2 f x = 0 := by
    by_contra k
    exact h (support_iteratedFDeriv_subset 2 k)
  simp [e]

theorem capSmoothTest_laplacian_L1_scale (hn : 2 ≤ n) (y : E) {r : ℝ} (hr : 0 < r) :
    (∫ x, |Δ (capSmoothTest y r) x| ∂ℒ) =
      r^(n-2)*(∫ x : E, |Δ (⇑(targetUnitBump E)) x| ∂ℒ) := by
  let f (x : E) := |Δ (⇑(targetUnitBump E)) x|
  have e (x : E) : |Δ (capSmoothTest y r) x| = (r⁻¹)^2*f (r⁻¹ • (x-y)) := by
    rw [capSmoothTest_laplacian,abs_mul,abs_of_nonneg (sq_nonneg _)]
  simp_rw [e,integral_const_mul]
  rw [integral_sub_right_eq_self (fun x ↦ f (r⁻¹ • x)) y,
    Measure.integral_comp_inv_smul_of_nonneg ℒ f hr.le,finrank_euclideanSpace_fin,smul_eq_mul]
  have e : (r⁻¹)^2*r^n = r^(n-2) := by
    have em : r^n = r^(n-2)*r^2 :=
      (congrArg (fun k : ℕ ↦ r^k) (Nat.sub_add_cancel hn).symm).trans (pow_add _ _ _)
    rw [em]
    have hc : (r⁻¹)^2*r^2 = 1 := by field_simp [hr.ne']
    calc
      _ = ((r⁻¹)^2*r^2)*r^(n-2) := by ring
      _ = _ := by rw [hc,one_mul]
  rw [← mul_assoc,e]

#print axioms capSmoothTest_laplacian_L1_scale
end
end WassersteinHarmonicMapUniqueness
