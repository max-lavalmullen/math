import MathProofs.WassersteinGaussianPredictionOptimal
import MathProofs.WassersteinGaussianHeatContinuousApprox

/-! The exact mean-square conditional heat prediction error tends to
zero for every square-integrable latent function, including singular
original laws. -/
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def amplitudeHeatDefect {q : ℕ} (μ : Measure (HeatCoord q)) (f : HeatCoord q → ℝ) (b : ℝ) : ℝ :=
  if h : 0 < b then
    let s := amplitudeHeatTime b
    let hs : s ≠ 0 := fun e ↦ (sq_pos_of_ne_zero h.ne').ne'
      (congrArg (fun t : ℝ≥0 ↦ (t:ℝ)) e)
    let k := gaussianHeatObservation (q:=q) s hs
    (∫ y,f y^2 ∂μ)-(∫ z,(observationFlux k μ f z)^2/observationDensity k μ z)
  else 0

theorem heatBoundedContinuous_approx_sq {q : ℕ} (μ : Measure (HeatCoord q))
    [IsProbabilityMeasure μ] {f : HeatCoord q → ℝ} (hf : MemLp f 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : HeatCoord q →ᵇ ℝ, MemLp g 2 μ ∧ (∫ y,(f y-g y)^2 ∂μ) ≤ ε := by
  let δ := Real.sqrt ε
  have δ0 : 0 < δ := Real.sqrt_pos.mpr hε
  obtain ⟨g,hg,mg⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤) (ε:=ENNReal.ofReal δ) (ne_of_gt (ENNReal.ofReal_pos.mpr δ0))
  refine ⟨g,mg,?_⟩
  let v (y : HeatCoord q) := f y-g y
  have hp : MemLp v 2 μ := hf.sub mg
  let V : Lp ℝ 2 μ := hp.toLp v
  have hV : ‖V‖ ≤ δ := by
    rw [show ‖V‖ = (eLpNorm v 2 μ).toReal from Lp.norm_toLp v hp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg).trans_eq (ENNReal.toReal_ofReal δ0.le)
  have HH : ‖V‖^2 = ∫ y,(f y-g y)^2 ∂μ := by
    rw [l2_norm_sq_eq_integral_general]
    exact integral_congr_ae (hp.coeFn_toLp.mono fun y hy ↦ congrArg (fun z : ℝ ↦ z^2) hy)
  rw [← HH]
  exact (pow_le_pow_left₀ (norm_nonneg V) hV 2).trans_eq (Real.sq_sqrt hε.le)

theorem amplitudeHeatDefect_bound {q : ℕ} (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {f : HeatCoord q → ℝ} (mf : Measurable f) (hf : MemLp f 2 μ)
    (g : HeatCoord q →ᵇ ℝ) (ig : MemLp g 2 μ) {b : ℝ} (hb : 0 < b) :
    0 ≤ amplitudeHeatDefect μ f b ∧
    amplitudeHeatDefect μ f b ≤
      2*(∫ y,(f y-g y)^2 ∂μ) + 2*(∫ p : HeatCoord q × HeatCoord q,
        (g p.1-g (p.1+b • p.2))^2 ∂(μ.prod (heatNoise q 1))) := by
  let s := amplitudeHeatTime b
  have hs : s ≠ 0 := fun e ↦ (sq_pos_of_ne_zero hb.ne').ne'
    (congrArg (fun t : ℝ≥0 ↦ (t:ℝ)) e)
  let k := gaussianHeatObservation (q:=q) s hs
  let X := HeatCoord q
  let J := gaussianObsJoint hs μ
  let T (p : X × X) := (p.1,p.1+b • p.2)
  let Z := μ.prod (heatNoise q 1)
  letI : IsProbabilityMeasure (heatNoise q 1) := heatNoise_probability q (by norm_num)
  have hT : Measurable T := measurable_fst.prodMk (measurable_fst.add (measurable_const.smul measurable_snd))
  have hJ : J = Z.map T := gaussian_joint_amplitude μ hb
  have FJ : IsFiniteMeasure J := observationJoint_finite _ _
  letI := FJ
  have mG : Measurable (fun z : X ↦ g z) := g.continuous.measurable
  have MG : MemLp g 2 (J.map Prod.snd) :=
    MemLp.of_bound mG.aestronglyMeasurable ‖g‖ (Eventually.of_forall g.norm_coe_le_norm)
  have best := observation_kinetic_defect_le_prediction k μ mf mG hf MG (gaussianMass_positive hs μ)
  have id := observation_kinetic_defect k μ mf hf (gaussianMass_positive hs μ)
  rw [amplitudeHeatDefect,dif_pos hb]
  change 0 ≤ _ ∧ _ ≤ _
  refine ⟨id.ge.trans' (integral_nonneg (fun p ↦ sq_nonneg _)),?_⟩
  have E : (∫ p,(f p.1-g p.2)^2 ∂J) =
      ∫ p,(f p.1-g (p.1+b • p.2))^2 ∂Z := by
    rw [hJ]
    exact integral_map hT.aemeasurable
      (((mf.comp measurable_fst).sub (mG.comp measurable_snd)).pow_const 2).aestronglyMeasurable
  refine best.trans (E.le.trans ?_)
  let u (p : X × X) := f p.1-g p.1
  let w (p : X × X) := g p.1-g (p.1+b • p.2)
  have U : MemLp u 2 Z := (hf.sub ig).comp_measurePreserving measurePreserving_fst
  have W : MemLp w 2 Z := by
    have gm : Measurable w := (mG.comp measurable_fst).sub
      (mG.comp (measurable_fst.add (measurable_const.smul measurable_snd)))
    apply MemLp.of_bound gm.aestronglyMeasurable (2*‖g‖)
    exact Eventually.of_forall fun p ↦ (norm_sub_le _ _).trans
      (by rw [two_mul]; exact add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _))
  have IU := (memLp_two_iff_integrable_sq U.aestronglyMeasurable).mp U
  have IW := (memLp_two_iff_integrable_sq W.aestronglyMeasurable).mp W
  have IA := (memLp_two_iff_integrable_sq (U.add W).aestronglyMeasurable).mp (U.add W)
  have C : (∫ p,(u p+w p)^2 ∂Z) ≤ ∫ p,(2:ℝ)*(u p)^2+2*(w p)^2 ∂Z :=
    integral_mono IA ((IU.const_mul (2:ℝ)).add (IW.const_mul (2:ℝ)))
      (fun p ↦ by nlinarith [sq_nonneg (u p-w p)])
  have Eu : (∫ p,(u p)^2 ∂Z) = ∫ y,(f y-g y)^2 ∂μ := by
    have Zm : (Z.map (Prod.fst : X × X → X)) = μ :=
      (measurePreserving_fst (μ:=μ) (ν:=heatNoise q 1)).map_eq
    change (∫ p,(f p.1-g p.1)^2 ∂Z) = _
    rw [← integral_map (μ:=Z) measurable_fst.aemeasurable
      ((mf.sub mG).pow_const 2).aestronglyMeasurable,Zm]
  have EA : (∫ p,(u p+w p)^2 ∂Z) = ∫ p,(f p.1-g (p.1+b • p.2))^2 ∂Z := by
    apply integral_congr_ae
    exact Eventually.of_forall fun p ↦ by dsimp [u,w]; ring
  rw [EA] at C
  have ES : (∫ p,(2:ℝ)*(u p)^2+2*(w p)^2 ∂Z) =
      (∫ p,(2:ℝ)*(u p)^2 ∂Z)+(∫ p,(2:ℝ)*(w p)^2 ∂Z) :=
    integral_add (IU.const_mul (2:ℝ)) (IW.const_mul (2:ℝ))
  rw [ES,integral_const_mul,integral_const_mul,Eu] at C
  exact C

theorem amplitudeHeatDefect_tendsto_zero {q : ℕ} (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {f : HeatCoord q → ℝ} (mf : Measurable f) (hf : MemLp f 2 μ) :
    Tendsto (amplitudeHeatDefect μ f) (𝓝 (0:ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨g,ig,J⟩ := heatBoundedContinuous_approx_sq μ hf (show 0 < ε/8 from by positivity)
  have A := (Metric.tendsto_nhds.mp (gaussianContinuousPredictor_mse_tendsto_zero μ g)) (ε/4) (by positivity)
  filter_upwards [A] with b hb
  by_cases h : 0 < b
  · obtain ⟨n,H⟩ := amplitudeHeatDefect_bound μ mf hf g ig h
    rw [Real.dist_eq,sub_zero,abs_of_nonneg n]
    rw [Real.dist_eq,sub_zero] at hb
    linarith [le_abs_self (∫ p : HeatCoord q × HeatCoord q,
      (g p.1-g (p.1+b • p.2))^2 ∂(μ.prod (heatNoise q 1)))]
  · simp only [amplitudeHeatDefect,dif_neg h,dist_self]
    exact he

#print axioms amplitudeHeatDefect_tendsto_zero
end
end WassersteinHarmonicMapUniqueness
