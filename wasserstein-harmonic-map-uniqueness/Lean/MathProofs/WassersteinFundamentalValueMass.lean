import MathProofs.WassersteinFundamentalFlux
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Uniform small-ball absolute mass for the fundamental potential,
including the logarithmic planar case. A single r^{3/2} upper bound
suffices to control the missing puncture term in the weak derivative. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem fundamental_profile_small_radius_envelope (hd : 2 ≤ d) {s : ℝ}
    (s0 : 0 < s) (s1 : s ≤ 1) :
    |fundamentalRadialProfile d (s^2)| ≤ 4*s^((3:ℝ)/2-(d:ℝ)) := by
  by_cases h : d = 2
  · subst d
    change |-Real.log (s^2)| ≤ 4*s^((3:ℝ)/2-2)
    simp only [abs_neg,Real.log_pow,Nat.cast_ofNat]
    have l0 := Real.log_nonpos s0.le s1
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2) l0)]
    have H := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos s0 (-(1:ℝ)/2))
    rw [Real.log_rpow s0] at H
    rw [show (3:ℝ)/2-2 = -1/2 by norm_num]
    linarith
  · have eq : (s^2)^(1-(d:ℝ)/2) = s^(2-(d:ℝ)) := by
      rw [← Real.rpow_natCast s 2,← Real.rpow_mul s0.le]
      congr 1
      push_cast
      ring
    rw [fundamentalRadialProfile,if_neg h,eq,abs_of_nonneg (Real.rpow_nonneg s0.le _)]
    exact (Real.rpow_le_rpow_of_exponent_ge s0 s1 (by linarith :
      (3:ℝ)/2-(d:ℝ) ≤ 2-(d:ℝ))).trans (by nlinarith [Real.rpow_nonneg s0.le ((3:ℝ)/2-(d:ℝ))])

set_option maxHeartbeats 1000000 in
theorem fundamental_value_envelope_ball_mass (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0:E) r, 4*‖x‖^((3:ℝ)/2-(d:ℝ)) ∂ℒ) =
        (d:ℝ)*(ℒ).real (ball 0 1)*(4*(r^((3:ℝ)/2)/((3:ℝ)/2))) := by
  have dp : 0 < d := zero_lt_two.trans_le hd
  have df : 0 < Module.finrank ℝ E := by simpa only [finrank_euclideanSpace_fin] using dp
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos df
  let f (t : ℝ) := (Iio r).indicator (fun s ↦ 4*s^((3:ℝ)/2-(d:ℝ))) t
  have eq : (ball (0:E) r).indicator (fun x : E ↦ 4*‖x‖^((3:ℝ)/2-(d:ℝ))) =
      fun x ↦ f ‖x‖ := by
    funext x
    have h : x ∈ ball (0:E) r ↔ ‖x‖ ∈ Iio r := by simp only [mem_ball,dist_zero_right,mem_Iio]
    by_cases hx : x ∈ ball (0:E) r
    · rw [indicator_of_mem hx,show f ‖x‖ = (Iio r).indicator (fun s ↦ 4*s^((3:ℝ)/2-(d:ℝ))) ‖x‖ from rfl,indicator_of_mem (h.mp hx)]
    · rw [indicator_of_notMem hx,show f ‖x‖ = (Iio r).indicator (fun s ↦ 4*s^((3:ℝ)/2-(d:ℝ))) ‖x‖ from rfl,indicator_of_notMem (h.not.mp hx)]
  rw [← integral_indicator isOpen_ball.measurableSet,eq,integral_fun_norm_addHaar,
    finrank_euclideanSpace_fin,nsmul_eq_mul,smul_eq_mul,← mul_assoc]
  congr 1
  calc
    (∫ t in Ioi (0:ℝ), t^(d-1) • f t) =
        ∫ t in Ioi (0:ℝ), (Iio r).indicator (fun s ↦ 4*s^((1:ℝ)/2)) t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have tp : 0 < t := ht
      change t^(d-1) • f t = (Iio r).indicator (fun s ↦ 4*s^((1:ℝ)/2)) t
      unfold f
      by_cases h : t ∈ Iio r
      · rw [indicator_of_mem h,indicator_of_mem h,smul_eq_mul]
        have e : t^(d-1)*t^((3:ℝ)/2-(d:ℝ)) = t^((1:ℝ)/2) := by
          rw [← Real.rpow_natCast t (d-1),← Real.rpow_add tp,Nat.cast_sub (by omega : 1 ≤ d)]
          congr 1
          push_cast
          ring
        rw [← mul_left_comm, e]
      · simp [indicator_of_notMem h]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iio,Set.Ioi_inter_Iio,integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hr.le,
        integral_rpow (Or.inl (by norm_num : -1 < (1:ℝ)/2))]
      norm_num

theorem sourceFundamentalPotential_value_integrable_small_ball_at_zero (hd : 2 ≤ d)
    {r : ℝ} (hr : 0 < r) (r1 : r ≤ 1) :
    IntegrableOn (sourceFundamentalPotential (0:E)) (ball 0 r) ℒ ∧
    (∫ x in ball (0:E) r, |sourceFundamentalPotential (0:E) x| ∂ℒ) ≤
        (d:ℝ)*(ℒ).real (ball 0 1)*(4*(r^((3:ℝ)/2)/((3:ℝ)/2))) := by
  have dp : 0 < d := zero_lt_two.trans_le hd
  have df : 0 < Module.finrank ℝ E := by simpa only [finrank_euclideanSpace_fin] using dp
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos df
  have nz : ∀ᵐ x : E ∂ℒ, x ≠ 0 := by
    apply ae_iff.mpr
    rw [show {x : E | ¬x ≠ 0} = {0} by ext x; simp, measure_singleton]
  have R : ∀ᵐ x : E ∂((ℒ).restrict (ball 0 r)),
      |sourceFundamentalPotential (0:E) x| ≤ 4*‖x‖^((3:ℝ)/2-(d:ℝ)) := by
    filter_upwards [ae_mono Measure.restrict_le_self nz,ae_restrict_mem isOpen_ball.measurableSet] with x hx hy
    have hnr : ‖x‖ ≤ 1 := ((by simpa only [mem_ball, dist_zero_right] using hy : ‖x‖ < r).le).trans r1
    simpa only [sourceFundamentalPotential,sub_zero] using
      fundamental_profile_small_radius_envelope hd (norm_pos_iff.mpr hx) hnr
  have m : Measurable (sourceFundamentalPotential (0:E)) := by
    unfold sourceFundamentalPotential fundamentalRadialProfile
    split <;> fun_prop
  have I : IntegrableOn (fun x : E ↦ 4*‖x‖^((3:ℝ)/2-(d:ℝ))) (ball 0 r) ℒ := by
    by_contra h
    have z := integral_undef h
    rw [fundamental_value_envelope_ball_mass hd hr] at z
    have vol1 : 0 < (ℒ : Measure E).real (ball 0 1) :=
      ENNReal.toReal_pos_iff.mpr ⟨isOpen_ball.measure_pos ℒ (nonempty_ball.mpr zero_lt_one),measure_ball_lt_top⟩
    have hD : (0:ℝ) < d := by exact_mod_cast dp
    exact (ne_of_gt (by positivity)) z
  have IΦ := I.mono' m.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using R)
  refine ⟨IΦ,?_⟩
  rw [← fundamental_value_envelope_ball_mass hd hr]
  exact integral_mono_ae IΦ.abs I R

#print axioms fundamental_profile_small_radius_envelope
#print axioms sourceFundamentalPotential_value_integrable_small_ball_at_zero
end
end WassersteinHarmonicMapUniqueness
