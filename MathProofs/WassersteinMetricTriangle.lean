import MathProofs.WassersteinCouplingGlue
import MathProofs.WassersteinEuclideanTarget

/-! Minkowski on the glued coupling gives the exact W₂ triangle
inequality for the paper's infimum of quadratic costs. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal BigOperators Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 800000

def wassersteinDistance {q : ℕ} (a b : Measure (Coord q)) : ℝ≥0∞ :=
  wassersteinSquared a b ^ (1/2:ℝ)

theorem quadraticCost_rpow_integral_eq_eLpNorm {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    (ρ : Measure Ω) (f g : Ω → Coord q) :
    (∫⁻ z, quadraticCost (f z,g z) ∂ρ) ^ (1/2:ℝ) =
      eLpNorm (fun z ↦ (euclideanCoordinates q).symm (f z-g z)) 2 ρ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  apply lintegral_congr
  intro z
  rw [ENNReal.rpow_two,← ofReal_norm_eq_enorm,← ENNReal.ofReal_pow (norm_nonneg _) 2,
    euclideanCoordinates_norm_sq] <;> rfl

theorem glued_cost_minkowski {q : ℕ} (τ : Measure ((Coord q × Coord q) × Coord q)) :
    (∫⁻ z, quadraticCost (z.1.1,z.2) ∂τ) ^ (1/2:ℝ) ≤
      (∫⁻ z, quadraticCost z.1 ∂τ) ^ (1/2:ℝ) +
      (∫⁻ z, quadraticCost (z.1.2,z.2) ∂τ) ^ (1/2:ℝ) := by
  rw [quadraticCost_rpow_integral_eq_eLpNorm τ (fun z ↦ z.1.1) Prod.snd,
    quadraticCost_rpow_integral_eq_eLpNorm τ (fun z ↦ z.1.1) (fun z ↦ z.1.2),
    quadraticCost_rpow_integral_eq_eLpNorm τ (fun z ↦ z.1.2) Prod.snd]
  let Q := (euclideanCoordinates q).symm
  let f (z : (Coord q × Coord q) × Coord q) := Q (z.1.1-z.1.2)
  let g (z : (Coord q × Coord q) × Coord q) := Q (z.1.2-z.2)
  have mf : Continuous f := Q.continuous.comp ((continuous_fst.comp continuous_fst).sub
    (continuous_snd.comp continuous_fst))
  have mg : Continuous g := Q.continuous.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)
  have e : (fun z : (Coord q × Coord q) × Coord q ↦ Q (z.1.1-z.2)) = f+g := by
    funext z
    change Q (z.1.1-z.2) = Q (z.1.1-z.1.2)+Q (z.1.2-z.2)
    rw [← map_add,sub_add_sub_cancel]
  change eLpNorm (fun z : (Coord q × Coord q) × Coord q ↦ Q (z.1.1-z.2)) 2 τ ≤ _
  rw [e]
  exact eLpNorm_add_le mf.measurable.aestronglyMeasurable mg.measurable.aestronglyMeasurable (by norm_num)

theorem wassersteinDistance_eq_iInf {q : ℕ} (a b : Measure (Coord q)) :
    wassersteinDistance a b =
      ⨅ π : {π : Measure (Coord q × Coord q) // π.map Prod.fst = a ∧ π.map Prod.snd = b},
        (∫⁻ yz, quadraticCost yz ∂π.val) ^ (1/2:ℝ) := by
  unfold wassersteinDistance wassersteinSquared
  exact (ENNReal.orderIsoRpow (1/2:ℝ) (by norm_num)).map_iInf _

theorem wassersteinDistance_triangle {q : ℕ} (a b c : Measure (Coord q))
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c] :
    wassersteinDistance a c ≤ wassersteinDistance a b + wassersteinDistance b c := by
  rw [wassersteinDistance_eq_iInf a b,wassersteinDistance_eq_iInf b c]
  apply ENNReal.le_iInf_add_iInf
  intro π σ
  haveI : IsProbabilityMeasure π.val := ⟨by
    have e := Measure.map_apply (μ:=π.val) measurable_fst MeasurableSet.univ
    simpa only [Set.preimage_univ,π.prop.1,measure_univ] using e.symm⟩
  haveI : IsProbabilityMeasure σ.val := ⟨by
    have e := Measure.map_apply (μ:=σ.val) measurable_fst MeasurableSet.univ
    simpa only [Set.preimage_univ,σ.prop.1,measure_univ] using e.symm⟩
  obtain ⟨τ,hτ,hσ⟩ := glue_couplings π.val σ.val (π.prop.2.trans σ.prop.1.symm)
  let G (z : (Coord q × Coord q) × Coord q) := (z.1.1,z.2)
  let H (z : (Coord q × Coord q) × Coord q) := (z.1.2,z.2)
  have mG : Measurable G := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have mH : Measurable H := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have g1 : (τ.map G).map Prod.fst = a := by
    rw [Measure.map_map measurable_fst mG]
    change τ.map (Prod.fst ∘ Prod.fst) = a
    rw [← Measure.map_map measurable_fst measurable_fst,hτ,π.prop.1]
  have g2 : (τ.map G).map Prod.snd = c := by
    rw [Measure.map_map measurable_snd mG]
    change τ.map (Prod.snd ∘ H) = c
    rw [← Measure.map_map measurable_snd mH,hσ,σ.prop.2]
  rw [wassersteinDistance_eq_iInf]
  refine (iInf_le _ ⟨τ.map G,g1,g2⟩).trans ?_
  change (∫⁻ z, quadraticCost z ∂τ.map G) ^ (1/2:ℝ) ≤ _
  rw [lintegral_map (quadraticCost_measurable q) mG,← hτ,← hσ,
    lintegral_map (quadraticCost_measurable q) measurable_fst,
    lintegral_map (quadraticCost_measurable q) mH]
  exact glued_cost_minkowski τ

#print axioms quadraticCost_rpow_integral_eq_eLpNorm
#print axioms glued_cost_minkowski
#print axioms wassersteinDistance_eq_iInf
#print axioms wassersteinDistance_triangle
end
end WassersteinHarmonicMapUniqueness
