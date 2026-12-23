import MathProofs.WassersteinScalarNonlocal
import MathProofs.WassersteinWeakGradientRiesz

/-! In a distributional pairing the translation of an arbitrary L² state
can be transferred onto the compact smooth test. -/
open MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem real_memLp_mul_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f ψ : X → ℝ} (mf : MemLp f 2 μ) (mψ : MemLp ψ 2 μ) :
    Integrable (fun x ↦ f x * ψ x) μ :=
  memLp_one_iff_integrable.mp (mψ.mul' mf)

theorem integral_scalarDQ_transfer {f ψ : E → ℝ}
    (mf : MemLp f 2 ℒ) (mψ : MemLp ψ 2 ℒ) (z : E) (t : ℝ) :
    (∫ x, scalarDQ f t x z * ψ x) = ∫ x, f x * scalarDQ ψ t x (-z) := by
  have tf : MemLp (fun x ↦ f (x+t•z)) 2 ℒ :=
    mf.comp_measurePreserving (measurePreserving_add_right ℒ _)
  have tg : MemLp (fun x ↦ ψ (x+t•(-z))) 2 ℒ :=
    mψ.comp_measurePreserving (measurePreserving_add_right ℒ _)
  have e : (∫ x, f (x+t•z) * ψ x) = ∫ x, f x * ψ (x+t•(-z)) := by
    rw [← integral_add_right_eq_self (fun x ↦ f (x+t•z) * ψ x) (t•(-z))]
    simp
  simp_rw [scalarDQ, show ∀ a b c : ℝ, (a-b)/t*c = (a*c-b*c)/t by intros; ring,
    show ∀ a b c : ℝ, a*((b-c)/t) = (a*b-a*c)/t by intros; ring, integral_div]
  rw [integral_sub (real_memLp_mul_integrable tf mψ) (real_memLp_mul_integrable mf mψ),
    integral_sub (real_memLp_mul_integrable mf tg) (real_memLp_mul_integrable mf mψ), e]

theorem integral_mul_scalarDQ_lp {f ψ : E → ℝ}
    (mf : MemLp f 2 ℒ) (mψ : MemLp ψ 2 ℒ) (z : E) (t : ℝ) :
    (∫ x, f x * scalarDQ ψ t x z) = inner ℝ (mf.toLp f) (scalarDQLp t z (mψ.toLp ψ)) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mf.coeFn_toLp, scalarDQLp_eq t z mψ] with x h1 h2
  rw [h2, h1, RCLike.inner_apply]
  simp [mul_comm]

theorem integral_scalarDQ_weak_tendsto {Ω : Set E} {f : E → ℝ}
    (mf : MemLp f 2 ℒ) (ψ : localSmoothTests Ω) (z : E) :
    Tendsto (fun t : ℝ ↦ ∫ x, scalarDQ f t x z * ψ.val x) (𝓝[>] 0)
      (𝓝 (-(∫ x, f x * fderiv ℝ ψ.val x z))) := by
  let mψ := localSmoothTests_memLp Ω ψ
  let md := localSmoothTests_fderiv_memLp Ω (-z) ψ
  have l := (scalarDQLp_smooth_strong (ψ.property.1.of_le (by simp)) mψ (-z) md).mono_left
    (nhdsGT_le_nhdsNE (0:ℝ))
  have t := (tendsto_const_nhds (x := mf.toLp f)).inner (𝕜 := ℝ) l
  have e : inner ℝ (mf.toLp f) (md.toLp _) = -(∫ x, f x * fderiv ℝ ψ.val x z) := by
    rw [L2.inner_def, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [mf.coeFn_toLp, md.coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply, map_neg]
    simp [mul_comm]
  rw [e] at t
  refine t.congr (fun a ↦ ?_)
  rw [integral_scalarDQ_transfer mf mψ, integral_mul_scalarDQ_lp mf mψ]

theorem integral_scalarDQ_weak_bound {Ω : Set E} {f : E → ℝ}
    (mf : MemLp f 2 ℒ) (ψ : localSmoothTests Ω) (z : E) {t : ℝ} (ht : t ≠ 0) :
    ‖∫ x, scalarDQ f t x z * ψ.val x‖ ≤
      ‖mf.toLp f‖ * ‖(localSmoothTests_fderiv_memLp Ω (-z) ψ).toLp _‖ := by
  let mψ := localSmoothTests_memLp Ω ψ
  rw [integral_scalarDQ_transfer mf mψ, integral_mul_scalarDQ_lp mf mψ]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (scalarDQLp_smooth_bound (ψ.property.1.of_le (by simp)) mψ (-z) _ t ht) (norm_nonneg _))

#print axioms integral_scalarDQ_transfer
#print axioms integral_scalarDQ_weak_tendsto
#print axioms integral_scalarDQ_weak_bound
end
end WassersteinHarmonicMapUniqueness
