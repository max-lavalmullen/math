import MathProofs.WassersteinEntropyHeatMoment

/-! Uniform differential entropy estimate through singular initial data:
a fixed reference Gaussian controls the negative entropy by the second
moment, and the peak heat density supplies the logarithmic upper bound. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussian_entropy_density_integrable {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ᵐ y ∂μ, heatNormSq y ≤ R) :
    Integrable (fun z ↦ actualHeatDensity hs μ z * Real.log (actualHeatDensity hs μ z)) volume := by
  have hsp : 0 < (s : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hs
  obtain ⟨E,I,H⟩ := gaussian_heat_slice_entropy_envelope (q:=q) hsp (le_refl (s:ℝ)) hR
  have M := observation_density_measurable (gaussianHeatObservation s hs) μ
  exact I.mono' (M.mul M.log).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ H s le_rfl le_rfl μ hu z)

theorem gaussian_entropy_bounded_by_peak_and_moment {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ᵐ y ∂μ, heatNormSq y ≤ R) :
    let B := ∫ z, actualHeatDensity hs μ z * Real.log (actualHeatDensity hs μ z)
    Real.log (heatNormalizingConstant q 1) - (2*R + 4*(q:ℝ)*(s:ℝ))/4 ≤ B ∧
    B ≤ Real.log (heatNormalizingConstant q s) := by
  intro B
  let ρ := actualHeatDensity hs μ
  let g (z : HeatCoord q) := gaussianHeatDensity 1 (0,z)
  have P (z : HeatCoord q) : 0 < ρ z := gaussianMass_positive hs μ z
  have gP (z : HeatCoord q) : 0 < g z := gaussianHeatDensity_pos (by norm_num : (1:ℝ≥0) ≠ 0) _
  have nP : 0 < heatNormalizingConstant q (1:ℝ) := by
    have hp := Real.pi_pos
    unfold heatNormalizingConstant
    positivity
  have gL (z : HeatCoord q) : Real.log (g z) =
      Real.log (heatNormalizingConstant q 1) - heatNormSq z/4 := by
    dsimp only [g]
    rw [gaussianHeatDensity_eq_exp_sum]
    simp only [NNReal.coe_one,Pi.zero_apply,sub_zero,mul_one]
    rw [Real.log_mul nP.ne' (Real.exp_pos _).ne',Real.log_exp,neg_div,← sub_eq_add_neg]
    rfl
  have IL := gaussian_entropy_density_integrable hs μ hR hu
  obtain ⟨ρI,ρm⟩ := actualHeatLaw_mass hs μ
  obtain ⟨IZ,hZ⟩ := actualHeatLaw_second_moment hs μ hR hu
  have gI : Integrable g volume := gaussianHeatDensity_row_integrable 1 0
  have gm : (∫ z, g z) = 1 := gaussianHeatDensity_row_mass (by norm_num : (1:ℝ≥0) ≠ 0) 0
  let c := Real.log (heatNormalizingConstant q 1)
  have IQ : Integrable (fun z ↦ ρ z * Real.log (g z)) volume := by
    simp_rw [gL, mul_sub, ← mul_div_assoc]
    exact (ρI.mul_const c).sub (IZ.div_const 4)
  have HH (z : HeatCoord q) : ρ z - g z ≤ ρ z * Real.log (ρ z) - ρ z * Real.log (g z) := by
    have L := Real.one_sub_inv_le_log_of_pos (div_pos (P z) (gP z))
    rw [Real.log_div (P z).ne' (gP z).ne', inv_div] at L
    have := mul_le_mul_of_nonneg_left L (P z).le
    calc
      ρ z - g z = ρ z * (1 - g z / ρ z) := by field_simp [(P z).ne']
      _ ≤ _ := by linarith
  have LL := integral_mono (ρI.sub gI) (IL.sub IQ) HH
  change (∫ z, ρ z - g z) ≤ ∫ z, ρ z * Real.log (ρ z) - ρ z * Real.log (g z) at LL
  rw [integral_sub ρI gI,integral_sub IL IQ,ρm,gm] at LL
  have EQ : (∫ z, ρ z * Real.log (g z)) = c - (∫ z, ρ z * heatNormSq z)/4 := by
    simp_rw [gL,mul_sub,← mul_div_assoc]
    rw [integral_sub (ρI.mul_const c) (IZ.div_const 4),integral_mul_const,integral_div,ρm,one_mul]
  change (1:ℝ)-1 ≤ B - (∫ z, ρ z * Real.log (g z)) at LL
  rw [EQ] at LL
  constructor
  · dsimp [c] at LL
    linarith
  · have H (z : HeatCoord q) : ρ z ≤ heatNormalizingConstant q s := by
      let K := heatNormalizingConstant q s
      have Pp (y : HeatCoord q) : gaussianHeatDensity s (y,z) ≤ K := by
        rw [gaussianHeatDensity_eq_exp_sum]
        apply mul_le_of_le_one_right (by dsimp [K,heatNormalizingConstant]; positivity)
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          (by positivity)
      have hm : Measurable (fun y ↦ gaussianHeatDensity s (y,z)) :=
        (gaussianHeatDensity_measurable s q).comp (measurable_id.prodMk measurable_const)
      have I : Integrable (fun y ↦ gaussianHeatDensity s (y,z)) μ :=
        (integrable_const K).mono' hm.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by
            change |gaussianHeatDensity s (y,z)| ≤ K
            rw [abs_of_nonneg (gaussianHeatDensity_nonneg s (y,z))]
            exact Pp y)
      have H := integral_mono I (integrable_const (μ:=μ) K) Pp
      simpa [ρ,observationDensity,gaussianHeatObservation] using H
    have HP (z : HeatCoord q) : ρ z * Real.log (ρ z) ≤ ρ z * Real.log (heatNormalizingConstant q s) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (P z) (H z)) (P z).le
    have HH := integral_mono IL (ρI.mul_const (Real.log (heatNormalizingConstant q s))) HP
    rwa [integral_mul_const,ρm,one_mul] at HH

theorem log_heat_normalizer {q : ℕ} {s : ℝ} (hs : 0 < s) :
    Real.log (heatNormalizingConstant q s) =
      -(q:ℝ)/2 * (Real.log (4*Real.pi) + Real.log s) := by
  have hp : 0 < 4 * Real.pi := by have h := Real.pi_pos; positivity
  have ht := mul_pos hp hs
  unfold heatNormalizingConstant
  rw [Real.log_pow, Real.log_inv, Real.log_sqrt ht.le, Real.log_mul hp.ne' hs.ne']
  ring

theorem gaussian_entropy_endpoint_log_bound {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (hu1 : (s:ℝ) ≤ 1) (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hu : ∀ᵐ y ∂μ, heatNormSq y ≤ R) :
    |∫ z, actualHeatDensity hs μ z * Real.log (actualHeatDensity hs μ z)| ≤
      |Real.log (heatNormalizingConstant q 1)| + R/2 + (q:ℝ) +
        (q:ℝ)/2 * |Real.log (s:ℝ)| := by
  obtain ⟨L,U⟩ := gaussian_entropy_bounded_by_peak_and_moment hs μ hR hu
  have hp : 0 < (s:ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hs
  have nq : 0 ≤ (q:ℝ) := by positivity
  apply abs_le.mpr
  constructor
  · have Q : (q:ℝ)*(s:ℝ) ≤ q := mul_le_of_le_one_right nq hu1
    have F : 0 ≤ (q:ℝ)/2 * |Real.log (s:ℝ)| := by positivity
    have A := neg_abs_le (Real.log (heatNormalizingConstant q 1))
    linarith
  · rw [log_heat_normalizer hp] at U
    have H := (log_heat_normalizer (q:=q) (show 0 < (1:ℝ) by norm_num)).symm
    rw [Real.log_one,add_zero] at H
    have EE : -(q:ℝ)/2 * (Real.log (4*Real.pi) + Real.log (s:ℝ)) =
        Real.log (heatNormalizingConstant q 1) + (q:ℝ)/2 * (-Real.log (s:ℝ)) := by rw [← H]; ring
    rw [EE] at U
    have F := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log (s:ℝ))) (show 0 ≤ (q:ℝ)/2 by positivity)
    linarith [le_abs_self (Real.log (heatNormalizingConstant q 1))]

#print axioms gaussian_entropy_bounded_by_peak_and_moment
#print axioms gaussian_entropy_endpoint_log_bound
end
end WassersteinHarmonicMapUniqueness
