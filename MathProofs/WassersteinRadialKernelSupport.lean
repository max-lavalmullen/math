import MathProofs.WassersteinRadialScaleEquation

/-! Support, continuity and translation of the radial scale equation. -/
open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem harmonicProfile_zero {s : ℝ} (h : 1 ≤ s) : harmonicProfile s = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

theorem harmonicPrimitive_zero {s : ℝ} (h : 1 ≤ s) : harmonicPrimitive s = 0 := by
  have e : EqOn harmonicProfile 0 (uIcc (1:ℝ) s) := by
    intro z hz
    rw [uIcc_of_le h] at hz
    exact harmonicProfile_zero hz.1
  unfold harmonicPrimitive
  rw [intervalIntegral.integral_congr e]
  simp

theorem radialKernelScale_zero {r : ℝ} (hr : 0 < r) {x : E} (hx : r ≤ ‖x‖) :
    radialKernelScale r x = 0 := by
  have n : 1 ≤ ‖r⁻¹ • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),← div_eq_inv_mul]
    exact (one_le_div hr).mpr hx
  unfold radialKernelScale harmonicRadialKernel
  rw [harmonicProfile_zero (by nlinarith [sq_nonneg (‖r⁻¹ • x‖-1)]),mul_zero]

theorem radialPrimitiveScale_zero {r : ℝ} (hr : 0 < r) {x : E} (hx : r ≤ ‖x‖) :
    radialPrimitiveScale r x = 0 := by
  have n : 1 ≤ ‖r⁻¹ • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),← div_eq_inv_mul]
    exact (one_le_div hr).mpr hx
  unfold radialPrimitiveScale harmonicRadialPrimitive
  rw [harmonicPrimitive_zero (by nlinarith [sq_nonneg (‖r⁻¹ • x‖-1)]),mul_zero]

theorem radialPrimitiveScale_support {r : ℝ} (hr : 0 < r) (c : E) :
    tsupport (fun y : E ↦ radialPrimitiveScale r (y-c)) ⊆ Metric.closedBall c r := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra B
  have h : r ≤ ‖x-c‖ := by
    rw [Metric.mem_closedBall,dist_eq_norm] at B
    exact le_of_lt (lt_of_not_ge B)
  exact hx (radialPrimitiveScale_zero hr h)

theorem radialLaplacianScale_zero {r : ℝ} (hr : 0 < r) {x : E} (hx : r < ‖x‖) :
    Δ (radialPrimitiveScale r) x = 0 := by
  have e : radialPrimitiveScale (d:=d) r =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact radialPrimitiveScale_zero hr (le_of_lt hy)
  rw [(laplacian_congr_nhds e).eq_of_nhds]
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [iteratedFDeriv_two_apply]

theorem radialKernelScale_continuous (r : ℝ) : Continuous (radialKernelScale (d:=d) r) := by
  unfold radialKernelScale
  exact continuous_const.mul
    (harmonicRadialKernel_smooth.continuous.comp (continuous_const.smul continuous_id))

theorem radialLaplacian_continuousOn (c : E) :
    ContinuousOn (fun p : ℝ × E ↦ Δ (radialPrimitiveScale p.1) (p.2-c))
      (Ioi (0:ℝ) ×ˢ (univ : Set E)) := by
  let U := Ioi (0:ℝ) ×ˢ (univ : Set E)
  have non (p : ℝ × E) (hp : p ∈ U) : p.1 ≠ 0 := (show 0 < p.1 from hp.1).ne'
  have inv : ContinuousOn (fun p : ℝ × E ↦ p.1⁻¹) U :=
    continuous_fst.continuousOn.inv₀ non
  have zpow : ContinuousOn (fun p : ℝ × E ↦ p.1 ^ (-(d:ℤ))) U :=
    continuous_fst.continuousOn.zpow₀ _ (fun p hp ↦ Or.inl (non p hp))
  have X : ContinuousOn (fun p : ℝ × E ↦ p.1⁻¹ • (p.2-c)) U :=
    inv.smul (continuous_snd.sub continuous_const).continuousOn
  have hK := harmonicRadialKernel_smooth.continuous.comp_continuousOn X
  have hD := ((harmonicRadialKernel_smooth.continuous_fderiv (by simp)).comp_continuousOn X).clm_apply X
  refine ((zpow.mul inv).mul (((continuous_const (y := (d:ℝ))).continuousOn.mul hK).add hD)).congr ?_
  intro p hp
  exact radial_primitive_scale_laplacian (non p hp) _

theorem laplacian_translated_test (f : E → ℝ) (c y : E) :
    Δ (fun x ↦ f (x-c)) y = Δ f (y-c) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_comp_sub]

#print axioms radialPrimitiveScale_support
#print axioms radialLaplacianScale_zero
#print axioms radialLaplacian_continuousOn
#print axioms laplacian_translated_test
end
end WassersteinHarmonicMapUniqueness
