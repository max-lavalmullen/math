import MathProofs.WassersteinSmoothDistanceCutoff
import MathProofs.WassersteinZeroExtensionCutoffCriterion
import MathProofs.WassersteinLabelCovariance

/-! Quantitative reduction of zero extension to the normalized L² energy
of the actual metric collar. No chart-cover estimate is assumed here. -/
open MeasureTheory MeasureTheory.Measure Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1550000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
local notation "ℒ" => (volume : Measure E)

theorem weakDirectionalDerivative_zero_extend_of_metric_collar
    {U : Set E} (oU : IsOpen U) (bU : Bornology.IsBounded U) (nU : Uᶜ.Nonempty)
    {f G : E → ℝ} {e : E} (mf : MemLp f 2 ((ℒ).restrict U)) (mG : MemLp G 2 ((ℒ).restrict U))
    (hw : weakDirectionalDerivative ℒ U e f G)
    (δ : ℕ → ℝ) (dp : ∀ n, 0 < δ n) (dL : Tendsto δ atTop (𝓝 0))
    (energy : Tendsto (fun n ↦
      (∫ x in U ∩ {x | infDist x Uᶜ ≤ 4*δ n}, (f x)^2) / (δ n)^2) atTop (𝓝 0)) :
    weakDirectionalDerivative ℒ univ e (U.indicator f) (U.indicator G) := by
  choose χ cs cc cu cr c1 cd cz using fun n : ℕ ↦
    bounded_open_smooth_distance_cutoff oU bU (dp n)
  apply weakDirectionalDerivative_zero_extend_of_cutoff_error oU.measurableSet mf mG hw
    χ cs cc cu (fun n x ↦ (Real.norm_of_nonneg (cr n x).1).trans_le (cr n x).2)
  · filter_upwards [ae_restrict_mem (μ:=ℒ) oU.measurableSet] with x hx
    have hp : 0 < infDist x Uᶜ :=
      (oU.isClosed_compl.notMem_iff_infDist_pos nU).mp (fun h ↦ h hx)
    apply tendsto_const_nhds.congr'
    filter_upwards [dL.eventually_lt_const (show 0 < infDist x Uᶜ / 4 by positivity)]
      with n hn
    exact (c1 n x (by linarith)).symm
  · intro ψ ps pc
    let μ := (ℒ).restrict U
    let D (n : ℕ) (x : E) := fderiv ℝ (χ n) x e
    let J (n : ℕ) (x : E) := f x * D n x
    let C (n : ℕ) := {x : E | infDist x Uᶜ ≤ 4*δ n}
    have mC (n : ℕ) : MeasurableSet (C n) :=
      (isClosed_le (continuous_infDist_pt Uᶜ) continuous_const).measurableSet
    have mJ (n : ℕ) : MemLp (J n) 2 μ := by
      have hd : Continuous (D n) := ((cs n).continuous_fderiv (by simp)).clm_apply continuous_const
      have hp : HasCompactSupport (D n) := (cc n).fderiv_apply ℝ e
      obtain ⟨R,rR⟩ := hd.bounded_above_of_compact_support hp
      refine (mf.norm.const_mul (max R 0)).mono' (mf.aestronglyMeasurable.mul hd.aestronglyMeasurable) ?_
      refine Eventually.of_forall fun x ↦ ?_
      change ‖f x * D n x‖ ≤ max R 0 * ‖f x‖
      rw [norm_mul,mul_comm ‖f x‖]
      exact mul_le_mul_of_nonneg_right ((rR x).trans (le_max_left _ _)) (norm_nonneg _)
    have mψ : MemLp ψ 2 μ :=
      (show MemLp ψ 2 ℒ from ps.continuous.memLp_of_hasCompactSupport pc).mono_measure
        Measure.restrict_le_self
    have int_sq {h : E → ℝ} (hp : MemLp h 2 μ) : Integrable (fun x ↦ (h x)^2) μ := by
      simpa [Real.norm_eq_abs,sq_abs] using hp.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
    have iF := int_sq mf
    have est (n : ℕ) : (∫ x,(J n x)^2 ∂μ) ≤ ‖e‖^2 *
        ((∫ x in U ∩ C n,(f x)^2) / (δ n)^2) := by
      let R := (δ n)⁻¹ * ‖e‖
      have r0 : 0 ≤ R := mul_nonneg (inv_nonneg.mpr (dp n).le) (norm_nonneg _)
      have H (x : E) : ‖D n x‖ ≤ R :=
        ((fderiv ℝ (χ n) x).le_opNorm e).trans (mul_le_mul_of_nonneg_right (cd n x) (norm_nonneg _))
      have J2 : (∫ x,(J n x)^2 ∂μ) ≤ ∫ x,(C n).indicator (fun x ↦ R^2*(f x)^2) x ∂μ := by
        apply integral_mono (int_sq (mJ n)) ((iF.const_mul _).indicator (mC n))
        intro x
        by_cases hx : x ∈ C n
        · rw [indicator_of_mem hx]
          change (f x*D n x)^2 ≤ R^2*(f x)^2
          rw [mul_pow]
          have dz : (D n x)^2 ≤ R^2 := by
            simpa only [Real.norm_eq_abs,sq_abs] using (sq_le_sq₀ (norm_nonneg (D n x)) r0).mpr (H x)
          exact (mul_le_mul_of_nonneg_left dz (sq_nonneg _)).trans_eq (mul_comm _ _)
        · have z : D n x = 0 := by
            have h : 4*δ n < infDist x Uᶜ := lt_of_not_ge hx
            simp [D,cz n x h]
          rw [indicator_of_notMem hx]
          change (f x*D n x)^2 ≤ 0
          simp only [z,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),le_refl]
      rw [integral_indicator (mC n),integral_const_mul] at J2
      change (∫ x,(J n x)^2 ∂μ) ≤ R^2 * (∫ x,(f x)^2 ∂μ.restrict (C n)) at J2
      rw [Measure.restrict_restrict (mC n),inter_comm] at J2
      simpa only [R,mul_pow,inv_pow,div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm] using J2
    let Q (n : ℕ) : ℝ := ∫ x,J n x*ψ x ∂μ
    let M : ℝ := ∫ x,(ψ x)^2 ∂μ
    have m0 : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
    have B (n : ℕ) : (Q n)^2 ≤ (‖e‖^2*M) *
        ((∫ x in U ∩ C n,(f x)^2) / (δ n)^2) := by
      refine (integral_cauchy_schwarz_sq_real (mJ n) mψ).trans ?_
      simpa only [M,mul_comm,mul_assoc,mul_left_comm] using mul_le_mul_of_nonneg_right (est n) m0
    have L := (energy.const_mul (‖e‖^2*M))
    have L0 : Tendsto (fun n ↦ (‖e‖^2*M) * ((∫ x in U ∩ C n,(f x)^2) / (δ n)^2))
        atTop (𝓝 0) := by simpa only [mul_zero] using L
    have q2 := tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (x:=(0:ℝ))) L0 (fun n ↦ sq_nonneg (Q n)) B
    have qL : Tendsto Q atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have Ls : Tendsto (fun n ↦ Real.sqrt ((Q n)^2)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto (0:ℝ)).comp q2
      simpa only [Real.sqrt_zero,Real.sqrt_sq_eq_abs,Real.norm_eq_abs] using Ls
    apply qL.congr
    intro n
    unfold Q
    apply integral_congr_ae
    exact Eventually.of_forall (fun x ↦ by dsimp [J,D]; ring)

#print axioms weakDirectionalDerivative_zero_extend_of_metric_collar
end
end WassersteinHarmonicMapUniqueness
