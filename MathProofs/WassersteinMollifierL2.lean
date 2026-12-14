import MathProofs.WassersteinMollifierL1
import MathProofs.WassersteinDirectionalL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Strong L² approximation by the actual normed compact mollifiers.
The domination is by a fixed square plus an error vanishing in L¹;
assuming pointwise domination by the original function would be false. -/
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology Convolution ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem mollReal_sq_le (p : ContDiffBump (0 : E)) {g : E → ℝ} (hg : MemLp g 2 μ)
    (x : E) :
    (mollReal μ p g x)^2 ≤ mollReal μ p (fun y ↦ (g y)^2) x := by
  let m := p.normed μ
  let W : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (m y)
  let ν := μ.withDensity W
  have hm : Measurable W := p.continuous_normed.measurable.ennreal_ofReal
  have hfinite : ∀ᵐ y ∂μ, W y < ∞ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  haveI : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change ∫⁻ y, ENNReal.ofReal (m y) ∂μ = 1
    rw [← ofReal_integral_eq_lintegral_ofReal p.integrable_normed
      (Eventually.of_forall p.nonneg_normed), p.integral_normed, ENNReal.ofReal_one]⟩
  let F : E → ℝ := fun y ↦ g (x-y)
  have hmap (a : E → ℝ) (ha : LocallyIntegrable a μ) :
      Integrable (fun y ↦ m y * a (x-y)) μ :=
    p.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) p.continuous_normed ha x
  have hW (y : E) : (W y).toReal = m y := ENNReal.toReal_ofReal (p.nonneg_normed y)
  have hto (a : E → ℝ) :
      (∫ y, a y ∂ν) = ∫ y, m y * a y ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hm hfinite]
    simp only [hW, smul_eq_mul]
  have iν (a : E → ℝ) (ha : LocallyIntegrable a μ) :
      Integrable (fun y ↦ a (x-y)) ν := by
    apply (integrable_withDensity_iff_integrable_smul' hm hfinite).2
    simpa only [hW, smul_eq_mul] using hmap a ha
  have iG := (memLp_two_iff_integrable_sq hg.1).1 hg
  have iF : Integrable F ν := iν g (hg.locallyIntegrable (by norm_num))
  have iF2 : Integrable (fun y ↦ (F y)^2) ν := iν (fun y ↦ (g y)^2) iG.locallyIntegrable
  have J := convexOn_real_sq_univ.map_integral_le (μ := ν) (by fun_prop) isClosed_univ
    (Eventually.of_forall (fun _ ↦ mem_univ _)) iF iF2
  change (∫ y, F y ∂ν)^2 ≤ (∫ y, (F y)^2 ∂ν) at J
  rw [hto F, hto (fun y ↦ (F y)^2)] at J
  exact J

theorem mollReal_memLp (p : ContDiffBump (0 : E)) {g : E → ℝ} (hg : MemLp g 2 μ) :
    MemLp (mollReal μ p g) 2 μ := by
  have cl : Continuous (mollReal μ p g) :=
    p.hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
      p.continuous_normed (hg.locallyIntegrable (by norm_num))
  apply (memLp_two_iff_integrable_sq cl.aestronglyMeasurable).2
  apply (mollReal_integrable p ((memLp_two_iff_integrable_sq hg.1).1 hg)).mono'
  · exact (cl.pow 2).aestronglyMeasurable
  · exact Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact mollReal_sq_le p hg x

theorem mollReal_L2_sq_error {φ : ℕ → ContDiffBump (0 : E)}
    (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0))
    (h'φ : ∃ A : ℝ, ∀ᶠ n in atTop, (φ n).rOut ≤ A*(φ n).rIn)
    {g : E → ℝ} (hg : MemLp g 2 μ) :
    Tendsto (fun n ↦ ∫ x, (mollReal μ (φ n) g x-g x)^2 ∂μ) atTop (𝓝 0) := by
  let F (n : ℕ) (x : E) := (mollReal μ (φ n) g x-g x)^2
  let G (x : E) := (g x)^2
  let A (n : ℕ) (x : E) := min (F n x) (4*G x)
  have IntG : Integrable G μ := (memLp_two_iff_integrable_sq hg.1).1 hg
  have IntF (n : ℕ) : Integrable (F n) μ :=
    (memLp_two_iff_integrable_sq ((mollReal_memLp (φ n) hg).sub hg).1).1
      ((mollReal_memLp (φ n) hg).sub hg)
  have IntA (n : ℕ) : Integrable (A n) μ := (IntF n).inf (IntG.const_mul 4)
  obtain ⟨K,hK⟩ := h'φ
  have lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ mollReal μ (φ n) g x) atTop (𝓝 (g x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ hK
      (hg.locallyIntegrable (by norm_num))
  have aL : Tendsto (fun n ↦ ∫ x, A n x ∂μ) atTop (𝓝 0) := by
    conv_rhs => rw [← integral_zero E ℝ (μ := μ)]
    apply tendsto_integral_of_dominated_convergence (fun x ↦ 4*G x)
      (fun n ↦ (IntA n).1) (IntG.const_mul 4)
    · intro n
      exact Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (by dsimp [G]; positivity))]
        exact min_le_right _ _
    · filter_upwards [lim] with x hx
      have hh := ((hx.sub (tendsto_const_nhds (x := g x))).pow 2).min
        (tendsto_const_nhds (x := 4*G x))
      have hnon : 0 ≤ 4 * G x := by dsimp [G]; positivity
      simpa only [A, F, sub_self, zero_pow (show (2 : ℕ) ≠ 0 by decide), min_eq_left hnon] using hh
  have G_L1 := mollReal_L1 hφ ⟨K,hK⟩ IntG
  have target := aL.add ((tendsto_const_nhds (x := (2 : ℝ))).mul G_L1)
  simp only [mul_zero, add_zero] at target
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds target (fun n ↦
      integral_nonneg (fun x ↦ sq_nonneg _)) ?_
  intro n
  have INT : Integrable (fun x ↦ 2*|mollReal μ (φ n) G x-G x|) μ :=
    ((mollReal_integrable (φ n) IntG).sub IntG).abs.const_mul 2
  change (∫ x, F n x ∂μ) ≤ (∫ x, A n x ∂μ) + 2 * (∫ x, |mollReal μ (φ n) G x-G x| ∂μ)
  rw [← integral_const_mul, ← integral_add (IntA n) INT]
  apply integral_mono (IntF n) ((IntA n).add INT)
  intro x
  change F n x ≤ A n x + 2*|mollReal μ (φ n) G x-G x|
  have H := mollReal_sq_le (φ n) hg x
  change (mollReal μ (φ n) g x)^2 ≤ mollReal μ (φ n) G x at H
  by_cases hh : F n x ≤ 4*G x
  · rw [show A n x = F n x from min_eq_left hh]
    linarith [abs_nonneg (mollReal μ (φ n) G x-G x)]
  · rw [show A n x = 4*G x from min_eq_right (le_of_not_ge hh)]
    have q := le_abs_self (mollReal μ (φ n) G x-G x)
    dsimp only [F, G] at *
    nlinarith [sq_nonneg (mollReal μ (φ n) g x+g x)]

theorem mollReal_L2 {φ : ℕ → ContDiffBump (0 : E)}
    (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0))
    (h'φ : ∃ A : ℝ, ∀ᶠ n in atTop, (φ n).rOut ≤ A*(φ n).rIn)
    {g : E → ℝ} (hg : MemLp g 2 μ) :
    Tendsto (fun n ↦ (mollReal_memLp (φ n) hg).toLp _) atTop (𝓝 (hg.toLp g)) := by
  rw [Metric.tendsto_atTop]
  have h := mollReal_L2_sq_error hφ h'φ hg
  rw [Metric.tendsto_atTop] at h
  intro ε hε
  obtain ⟨N,hN⟩ := h (ε^2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hv := hN n hn
  rw [dist_eq_norm, ← (mollReal_memLp (φ n) hg).toLp_sub hg]
  have H := realLp_sq_norm ((mollReal_memLp (φ n) hg).sub hg)
  change _ = (∫ x, (mollReal μ (φ n) g x - g x)^2 ∂μ) at H
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦ sq_nonneg _), ← H] at hv
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 hv

#print axioms mollReal_sq_le
#print axioms mollReal_L2_sq_error
#print axioms mollReal_L2
end
end WassersteinHarmonicMapUniqueness
