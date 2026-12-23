import MathProofs.WassersteinDirectionalCutoff
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! The EVI cross term after the L² limit, including the moving domain
and averaging over a finite measure on directions. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [SigmaFinite μ] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [μ.IsAddRightInvariant]

theorem directional_cut_inner_eq {S : Set E} (hs : MeasurableSet S) (F G : Lp ℝ 2 μ) :
    inner ℝ (scalarLpCut S hs F) (scalarLpCut S hs G) =
      ∫ x, S.indicator (fun x ↦ F x * G x) x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [scalarLpCut_coe hs F, scalarLpCut_coe hs G] with x hF hG
  rw [hF, hG, RCLike.inner_apply]
  by_cases hx : x ∈ S <;> simp [hx, mul_comm]

theorem directional_pairing_evi_limit
    {ν : Measure E} [IsFiniteMeasure ν] {Ω : Set E} (hΩ : IsOpen Ω)
    {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    (mf : MemLp f 2 μ) (mg : MemLp g 2 μ)
    {v w : E → E → ℝ}
    (mv : ∀ z, MemLp (v z) 2 μ) (mw : ∀ z, MemLp (w z) 2 μ)
    (hv : ∀ᵐ z ∂ν, Tendsto (fun t : ℝ ↦ scalarDQLp t z (mf.toLp f)) (𝓝[≠] 0) (𝓝 ((mv z).toLp (v z))))
    (hw : ∀ᵐ z ∂ν, Tendsto (fun t : ℝ ↦ scalarDQLp t z (mg.toLp g)) (𝓝[≠] 0) (𝓝 ((mw z).toLp (w z))))
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᵐ z ∂ν,
      ‖scalarDQLp t z (mf.toLp f)‖ ≤ C ∧ ‖scalarDQLp t z (mg.toLp g)‖ ≤ D) :
    Tendsto (fun t : ℝ ↦ ∫ z : E, (∫ x : E,
        (scalarPairDomain Ω t z).indicator (fun x ↦ scalarDQ f t x z * scalarDQ g t x z) x ∂μ) ∂ν)
      (𝓝[≠] 0) (𝓝 (∫ z : E, (∫ x : E, Ω.indicator (fun x ↦ v z x * w z x) x ∂μ) ∂ν)) := by
  let K := scalarPairDomain Ω
  have hm (t : ℝ) (z : E) : MeasurableSet (K t z) := scalarPairDomain_measurable hΩ t z
  let F (t : ℝ) (z : E) := scalarDQLp t z (mf.toLp f)
  let G (t : ℝ) (z : E) := scalarDQLp t z (mg.toLp g)
  let Uf (t : ℝ) (z : E) := scalarLpCut (K t z) (hm t z) (F t z)
  let Ug (t : ℝ) (z : E) := scalarLpCut (K t z) (hm t z) (G t z)
  have he (t : ℝ) (z : E) :
      inner ℝ (Uf t z) (Ug t z) =
        ∫ x : E, (K t z).indicator (fun x ↦ scalarDQ f t x z * scalarDQ g t x z) x ∂μ := by
    simp only [Uf, Ug, directional_cut_inner_eq (hm t z)]
    apply integral_congr_ae
    filter_upwards [scalarDQLp_eq t z mf, scalarDQLp_eq t z mg] with x h1 h2
    change F t z x = scalarDQ f t x z at h1
    change G t z x = scalarDQ g t x z at h2
    by_cases hx : x ∈ K t z <;> simp [hx, h1, h2]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C*D)
  · filter_upwards with t
    have hs : MeasurableSet {p : E × E | p.2 ∈ K t p.1} :=
      (measurable_snd hΩ.measurableSet).inter
        ((continuous_snd.add (continuous_fst.const_smul t)).measurable hΩ.measurableSet)
    let Q := fun p : E × E ↦ scalarDQ f t p.2 p.1 * scalarDQ g t p.2 p.1
    have hDQ (a : E → ℝ) (ha : Measurable a) :
        Measurable (fun p : E × E ↦ scalarDQ a t p.2 p.1) :=
      ((ha.comp (continuous_snd.add (continuous_fst.const_smul t)).measurable).sub
        (ha.comp measurable_snd)).div_const t
    have hq : StronglyMeasurable ({p : E × E | p.2 ∈ K t p.1}.indicator Q) :=
      (((hDQ f hf).mul (hDQ g hg)).indicator hs).stronglyMeasurable
    have hj : StronglyMeasurable (fun z : E ↦ ∫ x : E, {p : E × E | p.2 ∈ K t p.1}.indicator Q (z,x) ∂μ) :=
      hq.integral_prod_right' (ν := μ)
    exact hj.aestronglyMeasurable
  · filter_upwards [hb] with t ht
    filter_upwards [ht] with z hz
    rw [← he t z]
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul ((scalarLpCut_norm_le (hm t z) _).trans hz.1)
        ((scalarLpCut_norm_le (hm t z) _).trans hz.2) (norm_nonneg _) hC)
  · exact integrable_const _
  · filter_upwards [hv,hw] with z hfz hgz
    let V := (mv z).toLp (v z)
    let W := (mw z).toLp (w z)
    have hl : Tendsto (fun t : ℝ ↦ inner ℝ (Uf t z) (Ug t z)) (𝓝[≠] 0)
        (𝓝 (inner ℝ (scalarLpCut Ω hΩ.measurableSet V) (scalarLpCut Ω hΩ.measurableSet W))) :=
      (scalarLpCut_moving hΩ z hfz).inner (scalarLpCut_moving hΩ z hgz)
    have ee : inner ℝ (scalarLpCut Ω hΩ.measurableSet V) (scalarLpCut Ω hΩ.measurableSet W) =
        ∫ x : E, Ω.indicator (fun x ↦ v z x * w z x) x ∂μ := by
      rw [directional_cut_inner_eq hΩ.measurableSet]
      apply integral_congr_ae
      filter_upwards [(mv z).coeFn_toLp, (mw z).coeFn_toLp] with x hvx hwx
      change V x = v z x at hvx
      change W x = w z x at hwx
      by_cases hx : x ∈ Ω <;> simp [hx, hvx, hwx]
    rw [ee] at hl
    exact hl.congr (fun t ↦ he t z)

#print axioms directional_cut_inner_eq
#print axioms directional_pairing_evi_limit
end
end WassersteinHarmonicMapUniqueness
