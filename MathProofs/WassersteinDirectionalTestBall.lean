import MathProofs.WassersteinDistributionDQ

/-! Exact norm of a compact test tensored with a directional weight,
and the Hilbert-space estimate on the actual moving-domain quotients. -/
open MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

abbrev ballDirections (d : ℕ) : Measure (SourceEuclidean d) :=
  volume.restrict (sourceBall d)

instance : IsFiniteMeasure (ballDirections d) :=
  ⟨by rw [ballDirections, Measure.restrict_apply_univ]; exact (sourceBall_compact d).measure_lt_top⟩

def movingDQ (Ω : Set E) (f : E → ℝ) (t : ℝ) (p : E × E) : ℝ :=
  (scalarPairDomain Ω t p.1).indicator (fun x ↦ scalarDQ f t x p.1) p.2

theorem movingDQ_memLp {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : Measurable f) (mf : MemLp f 2 ℒ) (t : ℝ) :
    MemLp (movingDQ Ω f t) 2 ((ballDirections d).prod ℒ) := by
  let ν := ballDirections d
  let Q := movingDQ Ω f t
  have hK : MeasurableSet {p : E × E | p.2 ∈ scalarPairDomain Ω t p.1} :=
    (measurable_snd hΩ.measurableSet).inter
      ((continuous_snd.add (continuous_fst.const_smul t)).measurable hΩ.measurableSet)
  have dq : Measurable (fun p : E × E ↦ scalarDQ f t p.2 p.1) :=
    ((hf.comp (continuous_snd.add (continuous_fst.const_smul t)).measurable).sub
      (hf.comp measurable_snd)).div_const t
  have mQ : Measurable Q := dq.indicator hK
  apply (memLp_two_iff_integrable_sq mQ.aestronglyMeasurable).mpr
  have hh (z : E) : MemLp (fun x : E ↦ Q (z,x)) 2 ℒ := by
    refine ((Lp.memLp (scalarDQLp t z (mf.toLp f))).ae_eq (scalarDQLp_eq t z mf)).indicator
      (scalarPairDomain_measurable hΩ t z)
  have hI (z : E) : Integrable (fun x : E ↦ Q (z,x) ^ 2) ℒ :=
    (memLp_two_iff_integrable_sq (hh z).1).1 (hh z)
  apply (integrable_prod_iff (mQ.pow_const 2).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall hI, ?_⟩
  apply (integrable_const (μ := ν) ((|t⁻¹| * (2 * ‖mf.toLp f‖))^2)).mono'
  · exact (mQ.pow_const 2).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  · apply Eventually.of_forall
    intro z
    let s := scalarPairDomain Ω t z
    let U := scalarLpCut s (scalarPairDomain_measurable hΩ t z) (scalarDQLp t z (mf.toLp f))
    have e : U =ᵐ[ℒ] fun x ↦ Q (z,x) := by
      filter_upwards [scalarLpCut_coe (scalarPairDomain_measurable hΩ t z) (scalarDQLp t z (mf.toLp f)),
        scalarDQLp_eq t z mf] with x hx hq
      change U x = s.indicator (scalarDQLp t z (mf.toLp f)) x at hx
      rw [hx]
      by_cases h : x ∈ s <;> simp [Q,movingDQ,← show s = scalarPairDomain Ω t z from rfl,h,hq]
    have sq : (∫ x, Q (z,x)^2) = ‖U‖^2 := by
      have H := realLp_sq_norm (Lp.memLp U)
      rw [Lp.toLp_coeFn] at H
      exact (integral_congr_ae (e.fun_comp (fun y : ℝ ↦ y^2))).symm.trans H.symm
    change ‖∫ x, ‖Q (z,x)^2‖‖ ≤ _
    simp_rw [Real.norm_of_nonneg (sq_nonneg (_ : ℝ))]
    rw [sq, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg U)
      ((scalarLpCut_norm_le _ _).trans (scalarDQLp_uniform_t t z _)) 2

def ballTensorTest (ψ : E → ℝ) (v : E) (p : E × E) : ℝ :=
  ψ p.2 * inner ℝ v p.1

theorem ballTensorTest_memLp {ψ : E → ℝ} (hψ : Measurable ψ)
    (mψ : MemLp ψ 2 ℒ) (v : E) :
    MemLp (ballTensorTest ψ v) 2 ((ballDirections d).prod ℒ) := by
  let ν := ballDirections d
  have hZ : Integrable (fun z : E ↦ (inner ℝ v z)^2) ν :=
    ((continuous_const.inner continuous_id).pow 2).continuousOn.integrableOn_compact
      (sourceBall_compact d)
  have hP := (memLp_two_iff_integrable_sq mψ.1).1 mψ
  have hQ : Measurable (ballTensorTest ψ v) :=
    (hψ.comp measurable_snd).mul (continuous_const.inner continuous_fst).measurable
  apply (memLp_two_iff_integrable_sq hQ.aestronglyMeasurable).mpr
  convert hZ.mul_prod hP using 1
  funext p
  simp [ballTensorTest, mul_pow, mul_comm]

theorem ballTensorTest_sq_norm {ψ : E → ℝ} (hψ : Measurable ψ)
    (mψ : MemLp ψ 2 ℒ) (v : E) :
    ‖(ballTensorTest_memLp hψ mψ v).toLp _‖^2 =
      ‖mψ.toLp _‖^2 * (lmtvCd d * ‖v‖^2) := by
  let ν := ballDirections d
  have hZ : Integrable (fun z : E ↦ (inner ℝ v z)^2) ν :=
    ((continuous_const.inner continuous_id).pow 2).continuousOn.integrableOn_compact
      (sourceBall_compact d)
  have hP := (memLp_two_iff_integrable_sq mψ.1).1 mψ
  rw [realLp_sq_norm, realLp_sq_norm mψ]
  have e : (fun p : E × E ↦ (ballTensorTest ψ v p)^2) =
    fun p ↦ (inner ℝ v p.1)^2 * (ψ p.2)^2 := by
    ext p
    simp [ballTensorTest,mul_pow,mul_comm]
  rw [e, integral_prod_mul (fun z : E ↦ (inner ℝ v z)^2) (fun x : E ↦ (ψ x)^2), mul_comm]
  congr 1
  simpa only [← pow_two, real_inner_self_eq_norm_sq] using unitBall_direction_pairing v v

#print axioms movingDQ_memLp
#print axioms ballTensorTest_sq_norm
end
end WassersteinHarmonicMapUniqueness
