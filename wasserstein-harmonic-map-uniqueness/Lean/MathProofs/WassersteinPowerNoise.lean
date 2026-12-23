import MathProofs.WassersteinPowerAffinityGeneral
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Group.Prod

/-! Adding independent noise does not decrease the power integral of
the absolutely continuous part, even when the original law has a
singular part. The proof uses Tonelli and the probability Hölder bound. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ}
local notation "Y" => Coord q
local notation "ℒ" => (volume : Measure Y)

def lawPlusNoise (μ ρ : Measure Y) : Measure Y :=
  (μ.prod ρ).map (fun z : Y×Y ↦ z.1+z.2)

def translateAverageDensity (g : Y → ℝ≥0∞) (ρ : Measure Y) (x : Y) : ℝ≥0∞ :=
  ∫⁻ z, g (x-z) ∂ρ

theorem translateAverageDensity_measurable {ρ : Measure Y} [SFinite ρ]
    {g : Y → ℝ≥0∞} (mg : Measurable g) :
    Measurable (translateAverageDensity g ρ) := by
  have m : Measurable (fun z : Y×Y ↦ g (z.1-z.2)) :=
    mg.comp (measurable_fst.sub measurable_snd)
  exact m.lintegral_prod_right'

theorem lawPlusNoise_withDensity_left (ρ : Measure Y) [SFinite ρ]
    (g : Y → ℝ≥0∞) (mg : Measurable g) (fg : ∫⁻ x,g x ∂ℒ ≠ ⊤) :
    lawPlusNoise ((ℒ).withDensity g) ρ = (ℒ).withDensity (translateAverageDensity g ρ) := by
  haveI : IsFiniteMeasure ((ℒ).withDensity g) := ⟨by rwa [withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ,lt_top_iff_ne_top]⟩
  ext S hS
  have addM : Measurable (fun z : Y×Y ↦ z.1+z.2) := measurable_fst.add measurable_snd
  let i : Y → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have mi : Measurable i := measurable_const.indicator hS
  have left : lawPlusNoise ((ℒ).withDensity g) ρ S =
      ∫⁻ z : Y×Y, i (z.1+z.2) ∂((ℒ).withDensity g).prod ρ := by
    rw [lawPlusNoise,Measure.map_apply addM hS,← lintegral_indicator_one (addM hS)]
    congr 1
  rw [left,lintegral_prod_symm (fun z : Y×Y ↦ i (z.1+z.2)) (mi.comp addM).aemeasurable,withDensity_apply _ hS]
  have eq (z : Y) : (∫⁻ x,i (x+z) ∂(ℒ).withDensity g) = ∫⁻ x,g (x-z)*i x ∂ℒ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ mg (show Measurable (fun x : Y ↦ i (x+z)) from mi.comp (measurable_id.add_const z))]
    have hm : Measurable (fun x : Y ↦ g (x-z)*i x) :=
      (mg.comp (measurable_id.sub_const z)).mul mi
    have tr := (measurePreserving_add_right ℒ z).lintegral_comp hm
    simpa only [Function.comp_apply,add_sub_cancel_right] using tr
  simp_rw [eq]
  have mulM : Measurable (fun z : Y×Y ↦ g (z.1-z.2)*i z.1) :=
    (mg.comp (measurable_fst.sub measurable_snd)).mul (mi.comp measurable_fst)
  rw [← lintegral_prod_symm _ mulM.aemeasurable,lintegral_prod _ mulM.aemeasurable,
    ← lintegral_indicator hS]
  apply lintegral_congr
  intro x
  change (∫⁻ y, g (x-y)*i x ∂ρ) = S.indicator (translateAverageDensity g ρ) x
  rw [lintegral_mul_const _ (show Measurable (fun y : Y ↦ g (x-y)) from mg.comp (measurable_const.sub measurable_id))]
  by_cases hx : x ∈ S
  · simp [i,hx,translateAverageDensity]
  · simp [i,hx,translateAverageDensity]

theorem translateAverageDensity_rpow_gain {β : ℝ} (b0 : 0 < β) (b1 : β < 1)
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (g : Y → ℝ≥0∞) (mg : Measurable g) :
    (∫⁻ x,(g x)^β ∂ℒ) ≤ ∫⁻ x,(translateAverageDensity g ρ x)^β ∂ℒ := by
  have point (x : Y) : (∫⁻ z,(g (x-z))^β ∂ρ) ≤ (translateAverageDensity g ρ x)^β := by
    have B := lintegral_power_holder b0 b1 ρ (f:=fun z : Y ↦ g (x-z))
      (mg.comp (measurable_const.sub measurable_id)).aemeasurable
    simpa only [translateAverageDensity,measure_univ,ENNReal.one_rpow,mul_one] using B
  have E : (∫⁻ x, ∫⁻ z, (g (x-z))^β ∂ρ ∂ℒ) = ∫⁻ x,(g x)^β ∂ℒ := by
    have m : Measurable (fun b : Y×Y ↦ (g (b.1-b.2))^β) :=
      (mg.comp (measurable_fst.sub measurable_snd)).pow_const _
    rw [← lintegral_prod _ m.aemeasurable,lintegral_prod_symm _ m.aemeasurable]
    have eq (z : Y) : (∫⁻ x, (g (x-z))^β ∂ℒ) = ∫⁻ x, (g x)^β ∂ℒ := by
      simp only [sub_eq_add_neg]
      exact (measurePreserving_add_right ℒ (-z)).lintegral_comp (mg.pow_const _)
    simp_rw [eq]
    rw [lintegral_const,measure_univ,mul_one]
  exact E.symm.trans_le (lintegral_mono point)

theorem lawPlusNoise_mono_left {μ ν : Measure Y} (hμν : μ ≤ ν) (ρ : Measure Y) [SFinite ρ] :
    lawPlusNoise μ ρ ≤ lawPlusNoise ν ρ := by
  refine Measure.map_mono ?_ (measurable_fst.add measurable_snd)
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.prod_apply hs,Measure.prod_apply hs]
  exact lintegral_mono' hμν le_rfl

theorem rnDeriv_mono_of_finite {μ ν ξ : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ξ]
    (hμν : μ ≤ ν) : ∀ᵐ x ∂ξ, μ.rnDeriv ξ x ≤ ν.rnDeriv ξ x := by
  have h : (ν-μ)+μ = ν := Measure.sub_add_cancel_of_le hμν
  have A := Measure.rnDeriv_add' (ν-μ) μ ξ
  rw [h] at A
  filter_upwards [A] with x hx
  change ν.rnDeriv ξ x = (ν-μ).rnDeriv ξ x+μ.rnDeriv ξ x at hx
  rw [hx]
  exact le_add_left (le_refl _)

theorem lawPlusNoise_affinityMass_gain {β : ℝ} (b0 : 0 < β) (b1 : β < 1)
    (μ ρ : Measure Y) [IsFiniteMeasure μ] [IsProbabilityMeasure ρ] :
    cellAffinityMass β μ ℒ univ ≤ cellAffinityMass β (lawPlusNoise μ ρ) ℒ univ := by
  let g := μ.rnDeriv ℒ
  have mg := Measure.measurable_rnDeriv μ ℒ
  have fg : ∫⁻ x,g x ∂ℒ ≠ ⊤ := (Measure.lintegral_rnDeriv_lt_top μ ℒ).ne
  have ms : lawPlusNoise ((ℒ).withDensity g) ρ ≤ lawPlusNoise μ ρ :=
    lawPlusNoise_mono_left (Measure.withDensity_rnDeriv_le _ _) _
  letI : IsFiniteMeasure (lawPlusNoise μ ρ) := inferInstanceAs (IsFiniteMeasure ((μ.prod ρ).map _))
  letI : IsFiniteMeasure (lawPlusNoise ((ℒ).withDensity g) ρ) :=
    isFiniteMeasure_of_le _ ms
  have ms' := rnDeriv_mono_of_finite (ξ:=ℒ) ms
  rw [lawPlusNoise_withDensity_left ρ g mg fg] at ms'
  have good := Measure.rnDeriv_withDensity ℒ (translateAverageDensity_measurable (ρ:=ρ) mg)
  have order : ∀ᵐ x ∂ℒ, translateAverageDensity g ρ x ≤ (lawPlusNoise μ ρ).rnDeriv ℒ x := by
    filter_upwards [ms',good] with x hm hg
    change ((ℒ).withDensity (translateAverageDensity g ρ)).rnDeriv ℒ x = _ at hg
    rwa [hg] at hm
  simp only [cellAffinityMass,setLIntegral_univ]
  apply (translateAverageDensity_rpow_gain b0 b1 ρ g mg).trans
  apply lintegral_mono_ae
  exact order.mono fun _ h ↦ ENNReal.rpow_le_rpow h b0.le

theorem lawPlusNoise_absolutelyContinuous (μ ρ : Measure Y) [SFinite ρ]
    (ac : ρ ≪ ℒ) : lawPlusNoise μ ρ ≪ ℒ := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS h0
  have addM : Measurable (fun z : Y×Y ↦ z.1+z.2) := measurable_fst.add measurable_snd
  rw [lawPlusNoise,Measure.map_apply addM hS,Measure.prod_apply (addM hS)]
  have eq (x : Y) : ρ (Prod.mk x ⁻¹' ((fun z : Y×Y ↦ z.1+z.2) ⁻¹' S)) = 0 := by
    apply ac
    change ℒ ((fun y : Y ↦ x+y) ⁻¹' S) = 0
    rw [← Measure.map_apply (show Measurable (fun y : Y ↦ x+y) from measurable_const.add measurable_id) hS,
      (measurePreserving_add_left ℒ x).map_eq]
    exact h0
  simp only [eq,lintegral_zero]

#print axioms lawPlusNoise_absolutelyContinuous
#print axioms translateAverageDensity_measurable
#print axioms lawPlusNoise_withDensity_left
#print axioms translateAverageDensity_rpow_gain
#print axioms rnDeriv_mono_of_finite
#print axioms lawPlusNoise_affinityMass_gain
end
end WassersteinHarmonicMapUniqueness
