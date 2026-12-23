import MathProofs.WassersteinUnitBallIsotropy
import MathProofs.WassersteinDirectionalPairing
import MathProofs.WassersteinDirectionalSobolevLimit

/-! The actual normalized scalar limit on a Euclidean domain. The analytic
input is stated as directional graph approximability on the ambient
Lebesgue space, not supplied implicitly as a boundary regularity axiom. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

def directionGrad (G : E → E) (z : E) : E → ℝ := fun x ↦ inner ℝ (G x) z

theorem directionGrad_memLp {G : E → E} (hG : Measurable G)
    (hI : Integrable (fun x ↦ ‖G x‖^2) ℒ) (z : E) :
    MemLp (directionGrad G z) 2 ℒ := by
  have hm : AEStronglyMeasurable (directionGrad G z) ℒ :=
    ((continuous_inner (𝕜 := ℝ)).measurable.comp (hG.prodMk measurable_const)).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).2
  apply (hI.const_mul (‖z‖^2)).mono'
  · exact (hm.aemeasurable.pow_const _).aestronglyMeasurable
  · exact Eventually.of_forall (fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hi := norm_inner_le_norm (𝕜 := ℝ) (G x) z
      have hq : ‖inner ℝ (G x) z‖ ^ 2 ≤ (‖G x‖ * ‖z‖)^2 := by
        nlinarith [norm_nonneg (inner ℝ (G x) z), norm_nonneg (G x), norm_nonneg z]
      rwa [Real.norm_eq_abs, sq_abs, mul_pow, mul_comm] at hq)

theorem directionGrad_norm_unit {G : E → E} (hG : Measurable G)
    (hI : Integrable (fun x ↦ ‖G x‖^2) ℒ) {z : E} (hz : ‖z‖ ≤ 1) :
    ‖(directionGrad_memLp hG hI z).toLp _‖ ≤ √(∫ x, ‖G x‖^2) := by
  have hnon : 0 ≤ ∫ x, ‖G x‖^2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hnon, realLp_sq_norm]
  apply integral_mono ((memLp_two_iff_integrable_sq (directionGrad_memLp hG hI z).1).1
    (directionGrad_memLp hG hI z)) hI
  intro x
  have q := (norm_inner_le_norm (𝕜 := ℝ) (G x) z).trans (mul_le_of_le_one_right (norm_nonneg _) hz)
  simp only [directionGrad, Real.norm_eq_abs] at q ⊢
  exact sq_le_sq.mpr (by simpa only [abs_abs, abs_norm] using q)

def scalarDirectionGraph (f : E → ℝ) (G : E → E) (mf : MemLp f 2 ℒ)
    (hG : Measurable G) (hI : Integrable (fun x ↦ ‖G x‖^2) ℒ) (z : E) : Prop :=
  ∃ a : ℕ → E → ℝ, (∀ n, ContDiff ℝ 1 (a n)) ∧
    ∃ ma : ∀ n, MemLp (a n) 2 ℒ, ∃ da : ∀ n, MemLp (fun x ↦ fderiv ℝ (a n) x z) 2 ℒ,
      Tendsto (fun n ↦ (ma n).toLp _) atTop (𝓝 (mf.toLp f)) ∧
      Tendsto (fun n ↦ (da n).toLp _) atTop (𝓝 ((directionGrad_memLp hG hI z).toLp _))

theorem unitBall_integrated_gradient (Ω : Set E) (hΩ : MeasurableSet Ω)
    {G H : E → E} (hG : Measurable G) (hH : Measurable H)
    (GI : Integrable (fun x ↦ ‖G x‖^2) ℒ) (HI : Integrable (fun x ↦ ‖H x‖^2) ℒ) :
    (∫ z : E in sourceBall d, ∫ x : E, Ω.indicator
      (fun x ↦ directionGrad G z x * directionGrad H z x) x) =
      lmtvCd d * ∫ x in Ω, inner ℝ (G x) (H x) := by
  let ν := (ℒ).restrict (sourceBall d)
  let η := (ℒ).restrict Ω
  haveI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact (sourceBall_compact d).measure_lt_top⟩
  simp_rw [integral_indicator hΩ]
  let K := fun p : E × E ↦ directionGrad G p.1 p.2 * directionGrad H p.1 p.2
  have Km : Measurable K :=
    ((continuous_inner (𝕜 := ℝ)).measurable.comp ((hG.comp measurable_snd).prodMk measurable_fst)).mul
    ((continuous_inner (𝕜 := ℝ)).measurable.comp ((hH.comp measurable_snd).prodMk measurable_fst))
  have Kint : Integrable K (ν.prod η) := by
    have hB : Integrable (fun p : E × E ↦ ‖G p.2‖^2 + ‖H p.2‖^2) (ν.prod η) :=
      (show Integrable (fun _ : E ↦ (1 : ℝ)) ν from integrable_const _).mul_prod
        ((GI.integrableOn (s := Ω)).add (HI.integrableOn (s := Ω))) |>.congr
          (Eventually.of_forall (fun p ↦ one_mul _))
    apply hB.mono' Km.aestronglyMeasurable
    have hz := ae_restrict_mem (μ := ℒ) (Metric.isClosed_closedBall.measurableSet :
        MeasurableSet (sourceBall d))
    have hza : ∀ᵐ p : E × E ∂ν.prod η, p.1 ∈ sourceBall d :=
      (Measure.ae_prod_iff_ae_ae (p := fun p : E × E ↦ p.1 ∈ sourceBall d)
        (measurable_fst Metric.isClosed_closedBall.measurableSet)).2
        (hz.mono (fun z h ↦ Eventually.of_forall (fun _ ↦ h)))
    filter_upwards [hza] with p hz
    have hz' : ‖p.1‖ ≤ 1 := by simpa [sourceBall, Metric.mem_closedBall] using hz
    have a := (norm_inner_le_norm (𝕜 := ℝ) (G p.2) p.1).trans (mul_le_of_le_one_right (norm_nonneg _) hz')
    have b := (norm_inner_le_norm (𝕜 := ℝ) (H p.2) p.1).trans (mul_le_of_le_one_right (norm_nonneg _) hz')
    change ‖inner ℝ (G p.2) p.1 * inner ℝ (H p.2) p.1‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul a b (norm_nonneg _) (norm_nonneg _)).trans
      (by nlinarith [sq_nonneg (‖G p.2‖-‖H p.2‖), norm_nonneg (G p.2), norm_nonneg (H p.2)])
  have hp : (∫ z : E, (∫ x : E, K (z,x) ∂η) ∂ν) =
      ∫ x : E, (∫ z : E, K (z,x) ∂ν) ∂η := integral_integral_swap Kint
  rw [hp]
  simp_rw [show ∀ x : E, (∫ z : E, K (z,x) ∂ν) = lmtvCd d * inner ℝ (G x) (H x)
    from fun x ↦ unitBall_direction_pairing (G x) (H x), integral_const_mul]
  rfl

theorem normalized_scalarDirectional_limit (hd : 0 < d) {Ω : Set E} (hΩ : IsOpen Ω)
    {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    (mf : MemLp f 2 ℒ) (mg : MemLp g 2 ℒ)
    {G H : E → E} (hG : Measurable G) (hH : Measurable H)
    (GI : Integrable (fun x ↦ ‖G x‖^2) ℒ) (HI : Integrable (fun x ↦ ‖H x‖^2) ℒ)
    (af : ∀ z ∈ sourceBall d, scalarDirectionGraph f G mf hG GI z)
    (ag : ∀ z ∈ sourceBall d, scalarDirectionGraph g H mg hH HI z) :
    Tendsto (fun t : ℝ ↦ (∫ z : E in sourceBall d, ∫ x : E,
      (scalarPairDomain Ω t z).indicator (fun x ↦ scalarDQ f t x z * scalarDQ g t x z) x) / lmtvCd d)
      (𝓝[≠] 0) (𝓝 (∫ x in Ω, inner ℝ (G x) (H x))) := by
  let ν := (ℒ).restrict (sourceBall d)
  haveI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact (sourceBall_compact d).measure_lt_top⟩
  have hz : ∀ᵐ z ∂ν, z ∈ sourceBall d := ae_restrict_mem (μ := ℒ)
    (Metric.isClosed_closedBall.measurableSet : MeasurableSet (sourceBall d))
  have hA : ∀ᵐ z ∂ν, Tendsto (fun t : ℝ ↦ scalarDQLp t z (mf.toLp f)) (𝓝[≠] 0)
      (𝓝 ((directionGrad_memLp hG GI z).toLp _)) := hz.mono fun z hz ↦ by
    obtain ⟨a, ha, ma, da, qf, qg⟩ := af z hz
    exact scalarDQLp_of_graph_approximation z _ _ a ha ma da qf qg
  have hB : ∀ᵐ z ∂ν, Tendsto (fun t : ℝ ↦ scalarDQLp t z (mg.toLp g)) (𝓝[≠] 0)
      (𝓝 ((directionGrad_memLp hH HI z).toLp _)) := hz.mono fun z hz ↦ by
    obtain ⟨a, ha, ma, da, qf, qg⟩ := ag z hz
    exact scalarDQLp_of_graph_approximation z _ _ a ha ma da qf qg
  have hb : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᵐ z ∂ν,
      ‖scalarDQLp t z (mf.toLp f)‖ ≤ √(∫ x, ‖G x‖^2) ∧
      ‖scalarDQLp t z (mg.toLp g)‖ ≤ √(∫ x, ‖H x‖^2) := by
    have ht : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
    filter_upwards [ht] with t ht
    filter_upwards [hz] with z hz
    have nz : ‖z‖ ≤ 1 := by simpa [sourceBall, Metric.mem_closedBall] using hz
    obtain ⟨a, ha, ma, da, qf, qg⟩ := af z hz
    obtain ⟨b, hb, mb, db, qf', qg'⟩ := ag z hz
    exact ⟨(scalarDQLp_bound_of_graph_approximation z _ _ a ha ma da qf qg t ht).trans
      (directionGrad_norm_unit hG GI nz),
      (scalarDQLp_bound_of_graph_approximation z _ _ b hb mb db qf' qg' t ht).trans
      (directionGrad_norm_unit hH HI nz)⟩
  have hh := directional_pairing_evi_limit (ν := ν) hΩ hf hg mf mg
    (directionGrad_memLp hG GI) (directionGrad_memLp hH HI) hA hB
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hb
  change Tendsto _ _ (𝓝 (∫ z : E in sourceBall d, ∫ x : E,
    Ω.indicator (fun x ↦ directionGrad G z x * directionGrad H z x) x)) at hh
  rw [unitBall_integrated_gradient Ω hΩ.measurableSet hG hH GI HI] at hh
  have hc := (lmtvCd_pos hd).ne'
  simpa [mul_comm (lmtvCd d), hc] using hh.div_const (lmtvCd d)

#print axioms unitBall_integrated_gradient
#print axioms normalized_scalarDirectional_limit
end
end WassersteinHarmonicMapUniqueness
