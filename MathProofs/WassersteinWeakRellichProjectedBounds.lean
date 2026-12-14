import MathProofs.WassersteinWeightedFluxTestBound
import MathProofs.WassersteinWeightedL2Integrals

/-! A projected Rellich bound plus weak Caccioppoli gives the same
quantitative dual harmonic-measure bound without classical boundary
regularity. -/
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}

theorem projected_cutoff_flux_sq_of_weak_rellich
    {w c : X → ℝ} (wm : Measurable w) (cm : Measurable c)
    {B L : ℝ} (B0 : 0 ≤ B) (L0 : 0 ≤ L) (wbd : ∀ x, 0 ≤ w x ∧ w x ≤ B)
    (cbd : ∀ x, 1 ≤ c x ∧ c x ≤ 1+L^2)
    (b : Lp ℝ 2 μ) {R : ℝ} (H : (∫ x, w x*c x*(b x)^2 ∂μ) ≤ R) :
    Integrable (fun x => w x*(c x*b x)^2) μ ∧
      (∫ x, w x*(c x*b x)^2 ∂μ) ≤ (1+L^2)*R := by
  have p : Integrable (fun x => (b x)^2) μ := (Lp.memLp b).integrable_sq
  have Z : 0 ≤ 1+L^2 := by positivity
  have wMeas : AEStronglyMeasurable w μ := wm.aestronglyMeasurable
  have cMeas : AEStronglyMeasurable c μ := cm.aestronglyMeasurable
  have bm := Lp.aestronglyMeasurable b
  have bI : Integrable (fun x => w x*c x*(b x)^2) μ := by
    apply (p.const_mul (B*(1+L^2))).mono'
    · exact (wMeas.mul cMeas).mul (by simpa only [pow_two] using bm.mul bm)
    · apply Eventually.of_forall
      intro x
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (wbd x).1
        (zero_le_one.trans (cbd x).1)) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (wbd x).2 (cbd x).2 (zero_le_one.trans (cbd x).1) B0) (sq_nonneg _)
  have point (x : X) : w x*(c x*b x)^2 ≤ (1+L^2)*(w x*c x*(b x)^2) := by
    calc
      _ = c x*(w x*c x*(b x)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (cbd x).2
        (mul_nonneg (mul_nonneg (wbd x).1 (zero_le_one.trans (cbd x).1)) (sq_nonneg _))
  have i : Integrable (fun x => w x*(c x*b x)^2) μ := by
    apply (bI.const_mul (1+L^2)).mono'
    · exact wMeas.mul (by simpa only [pow_two] using (cMeas.mul bm).mul (cMeas.mul bm))
    · exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (wbd x).1 (sq_nonneg _))]
        exact point x
  refine ⟨i,(integral_mono i (bI.const_mul (1+L^2)) point).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left H Z

theorem signed_projected_flux_test_of_weak_rellich
    {w c f : X → ℝ} (wm : Measurable w) (cm : Measurable c)
    {B L : ℝ} (B0 : 0 ≤ B) (L0 : 0 ≤ L) (wbd : ∀ x, 0 ≤ w x ∧ w x ≤ B)
    (cbd : ∀ x, 1 ≤ c x ∧ c x ≤ 1+L^2)
    (b : Lp ℝ 2 μ) {R K : ℝ} (K0 : 0 ≤ K)
    (H : (∫ x, w x*c x*(b x)^2 ∂μ) ≤ R) (bulk : (1+L^2)*R ≤ K^2)
    (fL : MemLp f 2 μ) (cut : ∀ x, f x ≠ 0 → w x = 1) :
    (∫ x, f x*(c x*b x) ∂μ) ≤ K*Real.sqrt (∫ x, (f x)^2 ∂μ) := by
  obtain ⟨i,le⟩ := projected_cutoff_flux_sq_of_weak_rellich wm cm B0 L0 wbd cbd b H
  exact integral_test_mul_of_cutoff_flux_square fL (cm.mul (Lp.stronglyMeasurable b).measurable)
    wm (fun x => (wbd x).1) cut i K0 (le.trans bulk)

theorem weak_bulk_rellich_caccioppoli_compose {A B : Y → ℝ}
    (ai : Integrable A ν) (bi : Integrable B ν)
    {R C : ℝ} (C0 : 0 ≤ C)
    (rellich : R ≤ ∫ x, A x ∂ν)
    (nested : ∀ᵐ x ∂ν, A x ≤ 3*C*B x)
    {E : ℝ} (caccioppoli : (∫ x, B x ∂ν) ≤ 4*E) :
    R ≤ 12*C*E := by
  have i := integral_mono_ae ai (bi.const_mul (3*C)) nested
  rw [integral_const_mul] at i
  exact (rellich.trans (i.trans (mul_le_mul_of_nonneg_left caccioppoli (by positivity)))).trans_eq (by ring)

#print axioms projected_cutoff_flux_sq_of_weak_rellich
#print axioms signed_projected_flux_test_of_weak_rellich
#print axioms weak_bulk_rellich_caccioppoli_compose
end
end WassersteinHarmonicMapUniqueness
