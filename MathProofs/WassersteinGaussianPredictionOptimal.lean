import MathProofs.WassersteinObservationKinetic
import MathProofs.WassersteinGaussianJoint

/-! The true conditional heat predictor minimizes mean-square loss
among all square-integrable functions of the heated observation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal MeasureTheory
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem condExpL2_best_real {X : Type*} {m m₀ : MeasurableSpace X} {μ : @Measure X m₀}
    (hm : m ≤ m₀) (V U : Lp ℝ 2 μ) (hU : AEStronglyMeasurable[m] U μ) :
    ‖V-condExpL2 ℝ ℝ hm V‖^2 ≤ ‖V-U‖^2 := by
  let W : Lp ℝ 2 μ := condExpL2 ℝ ℝ hm V
  have hw : AEStronglyMeasurable[m] W μ := aestronglyMeasurable_condExpL2 (𝕜:=ℝ) hm V
  have e₁ : inner ℝ W W = inner ℝ V W := inner_condExpL2_eq_inner_fun (𝕜:=ℝ) hm V W hw
  have e₂ : inner ℝ W U = inner ℝ V U := inner_condExpL2_eq_inner_fun (𝕜:=ℝ) hm V U hU
  have cross : inner ℝ (V-W) (W-U) = 0 := by
    simp only [inner_sub_left,inner_sub_right,e₁,e₂]
    ring
  change ‖V-W‖^2 ≤ _
  have E : V-U = (V-W)+(W-U) := by abel
  rw [E,norm_add_sq_real,cross]
  nlinarith [sq_nonneg ‖W-U‖]

theorem observation_kinetic_defect_le_prediction {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {ν : Measure Z} [SigmaFinite ν] (k : ObservationDensity (Y:=Y) ν)
    (μ : Measure Y) [IsFiniteMeasure μ]
    {f : Y → ℝ} {g : Z → ℝ} (mf : Measurable f) (hg : Measurable g)
    (hf : MemLp f 2 μ) (ig : MemLp g 2 ((observationJoint k μ).map Prod.snd))
    (ρpos : ∀ z, 0 < observationDensity k μ z) :
    (∫ y,f y^2 ∂μ)-(∫ z,(observationFlux k μ f z)^2/observationDensity k μ z ∂ν) ≤
      ∫ p,(f p.1-g p.2)^2 ∂observationJoint k μ := by
  let J := observationJoint k μ
  have hm := (measurable_snd : Measurable (Prod.snd : Y × Z → Z)).comap_le
  let F (p : Y × Z) := f p.1
  let G (p : Y × Z) := g p.2
  have FI : MemLp F 2 J := hf.comp_measurePreserving ⟨measurable_fst,observationJoint_fst k μ⟩
  have GI : MemLp G 2 J := ig.comp_measurePreserving ⟨measurable_snd,rfl⟩
  let V : Lp ℝ 2 J := FI.toLp F
  let U : Lp ℝ 2 J := GI.toLp G
  let W : Lp ℝ 2 J := condExpL2 ℝ ℝ hm V
  have mgm : @Measurable (Y × Z) ℝ (MeasurableSpace.comap (Prod.snd : Y × Z → Z) inferInstance) _ G :=
    hg.comp (show @Measurable (Y × Z) Z (MeasurableSpace.comap (Prod.snd : Y × Z → Z) inferInstance) _ Prod.snd from Measurable.of_comap_le le_rfl)
  have gu : AEStronglyMeasurable[MeasurableSpace.comap (Prod.snd : Y × Z → Z) inferInstance] U J :=
    mgm.aestronglyMeasurable.congr GI.coeFn_toLp.symm
  have hw : W =ᵐ[J] fun p ↦ observationPredictor k μ f p.2 :=
    (FI.condExpL2_ae_eq_condExp' (𝕜:=ℝ) hm (FI.integrable (by norm_num))).trans
      (predictor_is_condExp k μ mf (hf.integrable (by norm_num)) ρpos).symm
  have best := condExpL2_best_real hm V U gu
  change ‖V-W‖^2 ≤ ‖V-U‖^2 at best
  have A : (fun p ↦ (V-W) p^2) =ᵐ[J] fun p ↦ (f p.1-observationPredictor k μ f p.2)^2 := by
    filter_upwards [Lp.coeFn_sub V W,FI.coeFn_toLp,hw] with p hp hv hW
    change (V-W) p = V p-W p at hp
    rw [hp,hv,hW]
  have B : (fun p ↦ (V-U) p^2) =ᵐ[J] fun p ↦ (f p.1-g p.2)^2 := by
    filter_upwards [Lp.coeFn_sub V U,FI.coeFn_toLp,GI.coeFn_toLp] with p hp hv hU
    change (V-U) p = V p-U p at hp
    rw [hp,hv,hU]
  rw [l2_norm_sq_eq_integral_general,l2_norm_sq_eq_integral_general,
    integral_congr_ae A,integral_congr_ae B] at best
  exact (observation_kinetic_defect k μ mf hf ρpos).le.trans best

#print axioms observation_kinetic_defect_le_prediction
end
end WassersteinHarmonicMapUniqueness
