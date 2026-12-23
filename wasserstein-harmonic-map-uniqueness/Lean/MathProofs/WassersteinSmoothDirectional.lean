import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-! Actual scalar difference quotients and the moving-domain cutoff
in the two-point EVI argument, first on smooth extensions. -/
open MeasureTheory Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def scalarDQ (f : E → ℝ) (t : ℝ) (x z : E) : ℝ :=
  (f (x + t • z) - f x) / t

theorem scalarDQ_pointwise {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (z : E)
    (hf : HasFDerivAt f f' x) :
    Tendsto (fun t ↦ scalarDQ f t x z) (𝓝[≠] (0 : ℝ)) (𝓝 (f' z)) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • z) z 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const z |>.const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • z)) (f' z) 0 :=
    (show HasFDerivAt f f' (x + (0 : ℝ) • z) by simpa using hf).comp_hasDerivAt 0 hline
  simpa only [scalarDQ, zero_smul, add_zero, zero_add, div_eq_inv_mul, smul_eq_mul]
    using hcomp.tendsto_slope_zero

theorem abs_scalarDQ_le {f : E → ℝ} {C : ℝ}
    (hf : Differentiable ℝ f) (hb : ∀ x, ‖fderiv ℝ f x‖ ≤ C)
    (x z : E) {t : ℝ} (ht : t ≠ 0) :
    |scalarDQ f t x z| ≤ C * ‖z‖ := by
  have hh := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun a _ ↦ hf a) (fun a _ ↦ hb a) (mem_univ x) (mem_univ (x+t•z))
  rw [scalarDQ, abs_div, div_le_iff₀ (abs_pos.mpr ht)]
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hh
  convert hh using 1 <;> simp only [Real.norm_eq_abs] <;> ring

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem smooth_DQ_cross_moving_domain
    {m n : Measure E} [IsFiniteMeasure m] [IsFiniteMeasure n]
    {Ω B : Set E} (hΩ : IsOpen Ω) (hB : MeasurableSet B)
    (hdir : ∀ z ∈ B, ‖z‖ ≤ 1) {f g : E → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfb : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (hgb : ∀ x, ‖fderiv ℝ g x‖ ≤ D) :
    Tendsto (fun t : ℝ ↦ ∫ p : E × E,
        Ω.indicator (fun _ ↦ scalarDQ f t p.1 p.2 * scalarDQ g t p.1 p.2) (p.1+t•p.2)
        ∂((m.restrict Ω).prod (n.restrict B))) (𝓝[≠] 0)
      (𝓝 (∫ p : E × E, fderiv ℝ f p.1 p.2 * fderiv ℝ g p.1 p.2
        ∂((m.restrict Ω).prod (n.restrict B)))) := by
  classical
  let M := (m.restrict Ω).prod (n.restrict B)
  have hp : ∀ᵐ p : E × E ∂M, p.1 ∈ Ω ∧ p.2 ∈ B := by
    have h₁ := ae_restrict_mem (μ := m) hΩ.measurableSet
    have h₂ := ae_restrict_mem (μ := n) hB
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : E × E ↦ p.1 ∈ Ω ∧ p.2 ∈ B) ?_).mpr
    · exact h₁.mono fun x hx ↦ h₂.mono fun z hz ↦ ⟨hx,hz⟩
    · exact (measurable_fst hΩ.measurableSet).inter (measurable_snd hB)
  have ht0 : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  have hshift (t : ℝ) : Continuous (fun p : E × E ↦ p.1+t•p.2) :=
    continuous_fst.add (continuous_snd.const_smul t)
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C*D)
  · filter_upwards with t
    refine Measurable.aestronglyMeasurable ?_
    change Measurable (fun p : E × E ↦
      (if p.1+t•p.2 ∈ Ω then scalarDQ f t p.1 p.2 *
        scalarDQ g t p.1 p.2 else 0))
    have dq (a : E → ℝ) (ha : Continuous a) : Continuous (fun p : E × E ↦ scalarDQ a t p.1 p.2) :=
      ((ha.comp (hshift t)).sub (ha.comp continuous_fst)).div_const t
    exact (((dq f hf.continuous).mul (dq g hg.continuous)).measurable).ite
      ((hshift t).measurable hΩ.measurableSet) measurable_const
  · filter_upwards [ht0] with t ht
    filter_upwards [hp] with p hp'
    by_cases hh : p.1+t•p.2 ∈ Ω
    · simp only [indicator_of_mem hh, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul
        ((abs_scalarDQ_le hf hfb _ _ ht).trans (mul_le_of_le_one_right hC (hdir _ hp'.2)))
        ((abs_scalarDQ_le hg hgb _ _ ht).trans (mul_le_of_le_one_right hD (hdir _ hp'.2)))
        (abs_nonneg _) hC
    · simp [indicator_of_notMem hh, mul_nonneg hC hD]
  · exact integrable_const _
  · filter_upwards [hp] with p hp'
    have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, p.1+t•p.2 ∈ Ω := by
      have h : Continuous (fun t : ℝ ↦ p.1+t•p.2) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hh : Tendsto (fun t : ℝ ↦ p.1+t•p.2) (𝓝[≠] 0) (𝓝 p.1) := by
        simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact hh.eventually (hΩ.mem_nhds hp'.1)
    have hl := (scalarDQ_pointwise p.2 (hf p.1).hasFDerivAt).mul
      (scalarDQ_pointwise p.2 (hg p.1).hasFDerivAt)
    apply hl.congr'
    filter_upwards [hnear] with t ht
    exact (indicator_of_mem ht (fun _ : E ↦ scalarDQ f t p.1 p.2 * scalarDQ g t p.1 p.2)).symm

#print axioms scalarDQ_pointwise
#print axioms abs_scalarDQ_le
#print axioms smooth_DQ_cross_moving_domain
end
end WassersteinHarmonicMapUniqueness
