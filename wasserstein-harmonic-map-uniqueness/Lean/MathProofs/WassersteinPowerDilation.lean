import MathProofs.WassersteinPowerAffinityGeneral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The actual Lebesgue power affinity of a dilated law scales exactly
with the Jacobian, including when the law has a singular component. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped NNReal ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ}
local notation "Y" => Coord q
local notation "ℒ" => (volume : Measure Y)

theorem cellAffinityMass_map_bimeasurable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {F : X → Z} (mF : MeasurableEmbedding F) (β : ℝ)
    (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    cellAffinityMass β (μ.map F) (ν.map F) univ = cellAffinityMass β μ ν univ := by
  simp only [cellAffinityMass,setLIntegral_univ]
  rw [mF.lintegral_map]
  apply lintegral_congr_ae
  filter_upwards [mF.rnDeriv_map μ ν] with x h
  rw [h]

theorem cellAffinityMass_smul_reference {X : Type*} [MeasurableSpace X]
    {β : ℝ} (b0 : 0 ≤ β) (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν]
    {c : ℝ≥0∞} (c0 : c ≠ 0) (ct : c ≠ ⊤) :
    cellAffinityMass β μ (c • ν) univ = c^(1-β)*cellAffinityMass β μ ν univ := by
  simp only [cellAffinityMass,setLIntegral_univ]
  rw [lintegral_smul_measure]
  have eq : (∫⁻ x, (μ.rnDeriv (c • ν) x)^β ∂ν) =
      ∫⁻ x, (c⁻¹)^β*(μ.rnDeriv ν x)^β ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_smul_right_of_ne_top' μ ν c0 ct] with x hx
    change μ.rnDeriv (c • ν) x = c⁻¹ * μ.rnDeriv ν x at hx
    rw [hx,ENNReal.mul_rpow_of_nonneg _ _ b0]
  rw [eq,lintegral_const_mul'' _ ((Measure.measurable_rnDeriv μ ν).pow_const β).aemeasurable,smul_eq_mul,
    ← mul_assoc]
  congr 1
  calc
    c * (c⁻¹)^β = c^(1:ℝ) * c^(-β) := by
      rw [ENNReal.rpow_one,ENNReal.rpow_neg,ENNReal.inv_rpow]
    _ = c^(1-β) := by rw [← ENNReal.rpow_add _ _ c0 ct,sub_eq_add_neg]

def dilationMeasurableEquiv (r : ℝ) (r0 : r ≠ 0) : Y ≃ᵐ Y :=
  { toFun := fun x ↦ r • x
    invFun := fun x ↦ r⁻¹ • x
    left_inv := fun x ↦ by change r⁻¹ • (r • x) = x; rw [smul_smul,inv_mul_cancel₀ r0,one_smul]
    right_inv := fun x ↦ by change r • (r⁻¹ • x) = x; rw [smul_smul,mul_inv_cancel₀ r0,one_smul]
    measurable_toFun := by change Measurable (fun x : Y ↦ r • x); exact measurable_const_smul _
    measurable_invFun := by change Measurable (fun x : Y ↦ r⁻¹ • x); exact measurable_const_smul _ }

def dilatedLaw (r : ℝ) (μ : Measure Y) : Measure Y := μ.map (fun x : Y ↦ r • x)

theorem dilatedLaw_affinityMass (β : ℝ) (b0 : 0 ≤ β) (b1 : β ≤ 1)
    {r : ℝ} (r0 : 0 < r) (μ : Measure Y) [IsFiniteMeasure μ] :
    cellAffinityMass β (dilatedLaw r μ) ℒ univ =
      (ENNReal.ofReal (r^q))^(1-β)*cellAffinityMass β μ ℒ univ := by
  let c := ENNReal.ofReal (r^q)
  have c0 : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos r0 _)
  have ct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let e : Y ≃ᵐ Y := dilationMeasurableEquiv r r0.ne'
  have law : μ.map e = dilatedLaw r μ := by rfl
  have vol : (ℒ).map e = c⁻¹ • ℒ := by
    change (ℒ).map (r • · : Y → Y) = c⁻¹ • ℒ
    rw [map_addHaar_smul ℒ r0.ne']
    have dim : Module.finrank ℝ Y = q := by simp [Coord]
    rw [dim,abs_of_pos (inv_pos.mpr (pow_pos r0 _)),ENNReal.ofReal_inv_of_pos (pow_pos r0 _)]
  have invdef : c⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ct
  have invtop : c⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr c0
  have H := cellAffinityMass_map_bimeasurable e.measurableEmbedding β μ ℒ
  rw [law,vol] at H
  haveI : IsFiniteMeasure (dilatedLaw r μ) := inferInstanceAs (IsFiniteMeasure (μ.map _))
  rw [cellAffinityMass_smul_reference b0 _ _ invdef invtop] at H
  have coeff : (c⁻¹)^(1-β) * c^(1-β) = 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr b1),ENNReal.inv_mul_cancel c0 ct,ENNReal.one_rpow]
  calc
    _ = c^(1-β)*((c⁻¹)^(1-β)*cellAffinityMass β (dilatedLaw r μ) ℒ univ) := by
      rw [← mul_assoc,mul_comm (c^(1-β)) ((c⁻¹)^(1-β)),coeff,one_mul]
    _ = _ := congrArg (fun z ↦ c^(1-β)*z) H

#print axioms cellAffinityMass_map_bimeasurable
#print axioms cellAffinityMass_smul_reference
#print axioms dilatedLaw_affinityMass
end
end WassersteinHarmonicMapUniqueness
