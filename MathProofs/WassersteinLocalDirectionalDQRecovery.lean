import MathProofs.WassersteinDistributionDQ
import MathProofs.WassersteinDirectionalCutoff

/-! A bound on just one family of local difference quotients yields the corresponding
    local weak derivative. This is the single-direction recovery required after the
    flattened boundary energy estimate, not an assumption of averaged isotropic energy. -/
open MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem weak_direction_of_uniform_local_scalarDQ {U : Set E} (hU : MeasurableSet U)
    {f : E → ℝ} (mf : MemLp f 2 ℒ) (z : E) {C : ℝ} (C0 : 0 ≤ C)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖scalarLpCut U hU (scalarDQLp t z (mf.toLp f))‖ ≤ C) :
    ∃ g : Lp ℝ 2 ℒ, ‖g‖ ≤ C ∧ weakDirectionalDerivative ℒ U z f (⇑g) := by
  apply weak_direction_of_bounded_test U mf z C0
  intro ψ
  have hL := (integral_scalarDQ_weak_tendsto mf ψ z).norm
  simp only [norm_neg] at hL
  apply le_of_tendsto hL
  filter_upwards [h] with t ht
  let P := localSmoothTestsLp U ψ
  let F := scalarLpCut U hU (scalarDQLp t z (mf.toLp f))
  have hf := scalarDQLp_eq t z mf
  have eq : (∫ x, scalarDQ f t x z * ψ.val x) = inner ℝ F P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [scalarLpCut_coe hU (scalarDQLp t z (mf.toLp f)),hf,
      (localSmoothTests_memLp U ψ).coeFn_toLp] with x hc hd hp
    change F x = U.indicator (⇑(scalarDQLp t z (mf.toLp f))) x at hc
    change P x = ψ.val x at hp
    rw [hc,hp,RCLike.inner_apply]
    by_cases hx : x ∈ U
    · simp [indicator_of_mem hx,hd,mul_comm]
    · have h0 : ψ.val x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (ψ.property.2.2 h))
      simp [h0]
  rw [eq]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg P))

#print axioms weak_direction_of_uniform_local_scalarDQ
end
end WassersteinHarmonicMapUniqueness
