import MathProofs.WassersteinSpatialDriftAction
import MathProofs.WassersteinPhaseTimeAction

/-! Sharp action control for the actual compact space-time regularization
of a finite-energy line phase law, allowing a nonnegative stationary floor. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H]
local notation "Y" => (Fin q → ℝ)
local notation "P" => (ℝ × Y)

theorem spacetime_regularized_drift_action {s a b ε : ℝ} (hab : a ≤ b)
    (l : Kernel ℝ Y) [IsMarkovKernel l]
    {v : P → H} (mv : Measurable v)
    (iv : Integrable (fun p ↦ ‖v p‖^2)
      (((volume : Measure ℝ).restrict (Ioc 0 s)).compProd l))
    {η : ℝ → ℝ} (mη : Measurable η) (pη : ∀ t, 0 ≤ η t)
    (bη : ∃ C, 0 ≤ C ∧ ∀ t, η t ≤ C) (iη : Integrable η volume)
    (nη : (∫ t, η t ∂volume) = 1) (sη : ∀ t ∉ Icc (-ε) ε, η t = 0)
    {χ : Y → ℝ} (mχ : Measurable χ) (pχ : ∀ z, 0 ≤ χ z)
    (iχ : Integrable χ volume) (nχ : (∫ z, χ z ∂volume) = 1)
    (bχ : ∃ C, 0 ≤ C ∧ ∀ z, χ z ≤ C)
    {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1)
    {c : Y → ℝ} (mc : Measurable c) (pc : ∀ z, 0 ≤ c z) :
    let ρ := ((volume : Measure ℝ).restrict (Ioc 0 s)).compProd l
    let w (t : ℝ) (z : Y) (p : P) := χ (z-p.2) * ((1-δ)*η (t-p.1))
    let r (t : ℝ) (z : Y) := (∫ p, w t z p ∂ρ) + δ*c z
    let j (t : ℝ) (z : Y) := ∫ p, w t z p • v p ∂ρ
    let drift (t : ℝ) (z : Y) := (r t z)⁻¹ • j t z
    (∫ t in Ioc a b, ∫ z, r t z * ‖drift t z‖^2 ∂volume) ≤
      ∫ t in Ioc (a-ε) (b+ε),
        (Ioc 0 s).indicator (fun u ↦ ∫ y, ‖v (u,y)‖^2 ∂l u) t := by
  intro ρ w r j drift
  obtain ⟨C,C0,hC⟩ := bη
  let A (t : ℝ) (p : P) : ℝ := η (t-p.1) * ‖v p‖^2
  have mA : Measurable (Function.uncurry A) :=
    (mη.comp (measurable_fst.sub (measurable_fst.comp measurable_snd))).mul
      (((mv.comp measurable_snd).norm).pow_const _)
  have pn (t p) : 0 ≤ A t p := mul_nonneg (pη _) (sq_nonneg _)
  have iA (t) : Integrable (A t) ρ :=
    iv.bdd_mul (mη.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
      ⟨C,fun p ↦ by
        change ‖η (t-p.1)‖ ≤ C
        rw [Real.norm_of_nonneg (pη _)]
        exact hC _⟩
  have mm : Measurable (fun t ↦ ∫ p, A t p ∂ρ) :=
    mA.stronglyMeasurable.integral_prod_right'.measurable
  have Jbound (t) : (∫ p, A t p ∂ρ) ≤ C * (∫ p, ‖v p‖^2 ∂ρ) := by
    rw [← integral_const_mul]
    exact integral_mono (iA t) (iv.const_mul C)
      (fun p ↦ mul_le_mul_of_nonneg_right (hC _) (sq_nonneg _))
  have iR : IntegrableOn (fun t ↦ ∫ p, A t p ∂ρ) (Ioc a b) := by
    haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    exact (integrable_const (C * (∫ p, ‖v p‖^2 ∂ρ))).mono'
      mm.aestronglyMeasurable (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg (pn t))]
        exact Jbound t)
  have bound (t) : (∫ z, r t z * ‖drift t z‖^2 ∂volume) ≤ ∫ p, A t p ∂ρ := by
    let wt (p : P) := (1-δ)*η (t-p.1)
    have mwt : Measurable wt := measurable_const.mul (mη.comp (measurable_const.sub measurable_fst))
    have nwt : ∀ p, 0 ≤ wt p := fun p ↦ mul_nonneg (sub_nonneg.mpr δ1) (pη _)
    have hWt : ∀ p, wt p ≤ η (t-p.1) := fun p ↦ by
      unfold wt
      nlinarith [mul_nonneg δ0 (pη (t-p.1))]
    have bWt : ∃ D, 0 ≤ D ∧ ∀ p, wt p ≤ D :=
      ⟨C,C0,fun p ↦ (hWt p).trans (hC _)⟩
    have H0 := spatial_regularized_drift_action ρ Prod.snd measurable_snd
      mχ pχ iχ nχ bχ mwt nwt bWt mv iv
      (measurable_const.mul mc) (fun z ↦ mul_nonneg δ0 (pc z))
    have iWt : Integrable (fun p ↦ wt p * ‖v p‖^2) ρ :=
      iv.bdd_mul mwt.aestronglyMeasurable
        ⟨C,fun p ↦ by rw [Real.norm_of_nonneg (nwt p)]; exact (hWt p).trans (hC _)⟩
    exact H0.2.trans (integral_mono iWt (iA t)
      (fun p ↦ mul_le_mul_of_nonneg_right (hWt p) (sq_nonneg _)))
  have N (t) : 0 ≤ ∫ z, r t z * ‖drift t z‖^2 ∂volume := by
    apply integral_nonneg
    intro z
    refine mul_nonneg (add_nonneg (integral_nonneg ?_) (mul_nonneg δ0 (pc z))) (sq_nonneg _)
    exact fun p ↦ mul_nonneg (pχ _) (mul_nonneg (sub_nonneg.mpr δ1) (pη _))
  exact (integral_mono_of_nonneg (ae_of_all _ N) iR (ae_of_all _ bound)).trans
    (phase_time_regularizer_bound hab l (mv.norm.pow_const _) (fun p ↦ sq_nonneg _)
      iv mη pη ⟨C,hC⟩ iη nη sη)

#print axioms spacetime_regularized_drift_action
end
end WassersteinHarmonicMapUniqueness
