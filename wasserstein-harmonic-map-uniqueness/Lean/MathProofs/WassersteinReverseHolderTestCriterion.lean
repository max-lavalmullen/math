import MathProofs.WassersteinCanonicalLocalHolderBridge
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! The positive-test formulation of the fixed-pole L² estimate implies
actual absolute continuity and a strong L² Radon–Nikodym density.
Testing only indicator functions would give a weaker conclusion; the
proof needs bounded truncations of the density as tests. -/
open MeasureTheory MeasureTheory.Measure Set Filter Metric
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Y : Type*} [MeasurableSpace Y]

set_option maxHeartbeats 1600000 in
theorem finiteMeasure_L2_density_of_positive_tests {μ σ : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure σ] {A : ℝ} (A0 : 0 ≤ A)
    (tests : ∀ f : Y → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
      (∃ M : ℝ, ∀ x, f x ≤ M) →
        (∫ x, f x ∂μ) ≤ A*Real.sqrt (∫ x, (f x)^2 ∂σ)) :
    μ ≪ σ ∧ ∃ hk : MemLp (fun x ↦ (μ.rnDeriv σ x).toReal) 2 σ,
      (∫ x, ((μ.rnDeriv σ x).toReal)^2 ∂σ) ≤ A^2 := by
  have ac : μ ≪ σ := by
    apply AbsolutelyContinuous.mk
    intro S Sm S0
    let f : Y → ℝ := S.indicator 1
    have f0 (x : Y) : 0 ≤ f x := by by_cases h : x ∈ S <;> simp [f,h]
    have f1 (x : Y) : f x ≤ 1 := by by_cases h : x ∈ S <;> simp [f,h]
    have ff (x : Y) : (f x)^2 = f x := by by_cases h : x ∈ S <;> simp [f,h]
    have T := tests f (measurable_const.indicator Sm) f0 ⟨1,f1⟩
    simp_rw [ff] at T
    change (∫ x, S.indicator 1 x ∂μ) ≤ A*Real.sqrt (∫ x, S.indicator 1 x ∂σ) at T
    rw [integral_indicator_one Sm,integral_indicator_one Sm] at T
    rw [show σ.real S = 0 by simp [measureReal_def,S0],Real.sqrt_zero,mul_zero] at T
    rw [measureReal_def] at T
    by_contra H
    exact (not_lt_of_ge T) (ENNReal.toReal_pos H (measure_lt_top μ S).ne)
  let k (x : Y) := (μ.rnDeriv σ x).toReal
  have km : Measurable k := (Measure.measurable_rnDeriv μ σ).ennreal_toReal
  have kn (x : Y) : 0 ≤ k x := ENNReal.toReal_nonneg
  let f (n : ℕ) (x : Y) := min (k x) (n:ℝ)
  have fm (n : ℕ) : Measurable (f n) := km.min measurable_const
  have fn (n : ℕ) (x : Y) : 0 ≤ f n x := le_min (kn x) (Nat.cast_nonneg n)
  have fnN (n : ℕ) (x : Y) : f n x ≤ n := min_le_right _ _
  have fi (n : ℕ) : Integrable (f n) μ := Integrable.of_bound (fm n).aestronglyMeasurable n
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (fn n x)]; exact fnN n x)
  have fj (n : ℕ) : Integrable (fun x ↦ (f n x)^2) σ :=
    Integrable.of_bound ((fm n).pow_const 2).aestronglyMeasurable ((n:ℝ)^2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (fn n x) (fnN n x) _)
  have square (n : ℕ) : (∫ x, (f n x)^2 ∂σ) ≤ A^2 := by
    have T := tests (f n) (fm n) (fn n) ⟨n,fnN n⟩
    have I : Integrable (fun x ↦ k x*f n x) σ := by
      simpa only [smul_eq_mul] using (integrable_rnDeriv_smul_iff ac).mpr (fi n)
    have E : (∫ x, k x*f n x ∂σ) = ∫ x, f n x ∂μ := by
      simpa only [smul_eq_mul] using (integral_rnDeriv_smul (f:=f n) ac)
    have ineq := integral_mono (fj n) I (fun x ↦ by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (fn n x))
    rw [E] at ineq
    have H := ineq.trans T
    have T0 : 0 ≤ (∫ x, (f n x)^2 ∂σ) := integral_nonneg (fun _ ↦ sq_nonneg _)
    have Sq := Real.sq_sqrt T0
    have Bd : Real.sqrt (∫ x, (f n x)^2 ∂σ) ≤ A := by
      by_contra! bad
      have pv := A0.trans_lt bad
      have hv := mul_lt_mul_of_pos_right bad pv
      nlinarith only [hv,H,Sq]
    calc
      _ = (Real.sqrt (∫ x, (f n x)^2 ∂σ))^2 := Sq.symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) Bd _
  let v (n : ℕ) (x : Y) : ℝ≥0∞ := ENNReal.ofReal ((f n x)^2)
  have vm (n : ℕ) : Measurable (v n) := ((fm n).pow_const 2).ennreal_ofReal
  have vmono : Monotone v := by
    intro a b ab x
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (fn a x) (min_le_min_left _ (by exact_mod_cast ab)) _)
  have vv (x : Y) : ENNReal.ofReal ((k x)^2) = ⨆ n, v n x := by
    refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (fn n x) (min_le_left _ _) _))
    obtain ⟨n,hn⟩ := exists_nat_ge (k x)
    have eq : v n x = ENNReal.ofReal ((k x)^2) := by
      unfold v f
      rw [min_eq_left hn]
    rw [← eq]
    exact le_iSup (fun n ↦ v n x) n
  have EL : (∫⁻ x, ENNReal.ofReal ((k x)^2) ∂σ) ≤ ENNReal.ofReal (A^2) := by
    simp_rw [vv]
    rw [lintegral_iSup vm vmono]
    apply iSup_le
    intro n
    change (∫⁻ x, ENNReal.ofReal ((f n x)^2) ∂σ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (fj n) (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (square n)
  have I2 : Integrable (fun x ↦ (k x)^2) σ := by
    have H := integrable_toReal_of_lintegral_ne_top
      (((km.pow_const 2).ennreal_ofReal).aemeasurable)
      ((EL.trans_lt ENNReal.ofReal_lt_top).ne)
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using H
  have D : (∫ x, (k x)^2 ∂σ) ≤ A^2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal I2 (ae_of_all _ fun _ ↦ sq_nonneg _)] at EL
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg A)).mp EL
  exact ⟨ac,(memLp_two_iff_integrable_sq km.aestronglyMeasurable).mpr I2,D⟩

variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem fixedPoleSurfaceL2ReverseHolder_of_positive_local_tests {Ω : Set E} {μ : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure (sourceSurface Ω)]
    {Q r₀ : ℝ} (Q0 : 0 < Q) (r0 : 0 < r₀)
    (h : ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      let D := closedBall y r
      0 < (sourceSurface Ω).real D ∧
        ∀ f : E → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
          (∃ M : ℝ, ∀ x, f x ≤ M) →
          (∫ x in D, f x ∂μ) ≤
            (Q*μ.real D/Real.sqrt ((sourceSurface Ω).real D)) *
              Real.sqrt (∫ x in D, (f x)^2 ∂sourceSurface Ω)) :
    FixedPoleSurfaceL2ReverseHolder (Ω:=Ω) μ := by
  refine ⟨Q,Q0,r₀,r0,?_⟩
  intro y hy r hr
  let D := closedBall y r
  let μ' := μ.restrict D
  let σ' := (sourceSurface Ω).restrict D
  obtain ⟨σ0,T⟩ := h y hy r hr
  let A := Q*μ.real D/Real.sqrt ((sourceSurface Ω).real D)
  have A0 : 0 ≤ A := div_nonneg (mul_nonneg Q0.le measureReal_nonneg) (Real.sqrt_nonneg _)
  obtain ⟨ac,kp,kb⟩ := finiteMeasure_L2_density_of_positive_tests (μ:=μ') (σ:=σ') A0 T
  let k := fun x ↦ (μ'.rnDeriv σ' x).toReal
  refine ⟨k,kp,?_,?_⟩
  · have bound : ‖kp.toLp k‖ ≤ A := by
      have eq := real_L2_norm_sq_eq_integral_memLp kp
      exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) A0 (eq.trans_le kb)
    have den0 := Real.sqrt_pos_of_pos σ0
    exact (mul_le_mul_of_nonneg_right bound den0.le).trans_eq (div_mul_cancel₀ _ den0.ne')
  · intro J Jm JD
    have E0 := (Measure.setIntegral_toReal_rnDeriv ac J).symm
    have R1 : μ'.real J = μ.real J := by
      unfold μ' Measure.real
      rw [Measure.restrict_apply Jm,inter_eq_left.mpr JD]
    have R2 : (σ').restrict J = (sourceSurface Ω).restrict J := by
      unfold σ'
      rw [Measure.restrict_restrict Jm,inter_eq_left.mpr JD]
    change μ'.real J = ∫ x, k x ∂(σ').restrict J at E0
    rwa [R1,R2] at E0

#print axioms finiteMeasure_L2_density_of_positive_tests
#print axioms fixedPoleSurfaceL2ReverseHolder_of_positive_local_tests
end
end WassersteinHarmonicMapUniqueness
