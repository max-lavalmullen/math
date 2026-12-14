import MathProofs.WassersteinGaussianEntropyMultiplierTail

/-! Both the exact tilted flux and its coordinate target derivative
satisfy a Gaussian envelope after integrating the latent law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussian_effective_flux_jet_tail {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {v : HeatCoord q → HeatCoord q} (j : Fin q)
    (mv : Measurable (fun y ↦ v y j)) (iv : Integrable (fun y ↦ v y j) μ)
    (a : ℝ) {R : ℝ} (hR : 0 ≤ R) (hu : ∀ᵐ y ∂μ, heatNormSq y ≤ R) :
    let J (z : HeatCoord q) := gaussianEffectiveFlux hs μ v a z j
    let D (z : HeatCoord q) := deriv (fun t ↦ J (Function.update z j t)) (z j)
    Measurable J ∧ Measurable D ∧
      ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∀ z,
      |J z| ≤ K*((1+heatNormSq z)*Real.exp (-c*heatNormSq z)) ∧
      |D z| ≤ K*((1+heatNormSq z)*Real.exp (-c*heatNormSq z)) := by
  intro J D
  let G (p : HeatCoord q × HeatCoord q) := gaussianHeatDensity s p
  let G₁ (p : HeatCoord q × HeatCoord q) := targetGaussianJet1 s j p.1 p.2
  let G₂ (p : HeatCoord q × HeatCoord q) := targetGaussianJet2 s j p.1 p.2
  have mG : Measurable G := gaussianHeatDensity_measurable s q
  have mδ : Measurable (fun p : HeatCoord q × HeatCoord q ↦ p.2 j-p.1 j) :=
    ((measurable_pi_apply j).comp measurable_snd).sub ((measurable_pi_apply j).comp measurable_fst)
  have mG₁ : Measurable G₁ := (mδ.neg.div_const _).mul mG
  have mG₂ : Measurable G₂ :=
    mG.mul (((mδ.pow_const 2).div_const _).sub measurable_const)
  obtain ⟨C,c,hC,hc,E⟩ := gaussianTargetJet_tail (q:=q) hs hR
  let M (z : HeatCoord q) := C*((1+heatNormSq z)*Real.exp (-c*heatNormSq z))
  have mp (z : HeatCoord q) : 0 ≤ M z := by
    have H : 0 ≤ heatNormSq z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp [M]; positivity
  have rowI {g : HeatCoord q × HeatCoord q → ℝ} (mg : Measurable g) (z : HeatCoord q)
      (H : ∀ᵐ y ∂μ, |g (y,z)| ≤ M z) : Integrable (fun y ↦ g (y,z)) μ := by
    exact (integrable_const (M z)).mono'
      (mg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using H)
  have weightedI {g : HeatCoord q × HeatCoord q → ℝ} (mg : Measurable g) (z : HeatCoord q)
      (H : ∀ᵐ y ∂μ, |g (y,z)| ≤ M z) : Integrable (fun y ↦ g (y,z)*v y j) μ := by
    apply (iv.abs.const_mul (M z)).mono'
      ((mg.comp (measurable_id.prodMk measurable_const)).mul mv).aestronglyMeasurable
    filter_upwards [H] with y hy
    change |g (y,z)*v y j| ≤ M z*|v y j|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  have g0 (z : HeatCoord q) : ∀ᵐ y ∂μ, |G (y,z)| ≤ M z := hu.mono fun y hy ↦ (E y z hy j).1
  have g1 (z : HeatCoord q) : ∀ᵐ y ∂μ, |G₁ (y,z)| ≤ M z := hu.mono fun y hy ↦ (E y z hy j).2.1
  have g2 (z : HeatCoord q) : ∀ᵐ y ∂μ, |G₂ (y,z)| ≤ M z := hu.mono fun y hy ↦ (E y z hy j).2.2
  have fJ (z : HeatCoord q) : J z = ∫ y, G (y,z)*v y j-a*G₁ (y,z) ∂μ := by
    dsimp only [J,gaussianEffectiveFlux]
    rw [(gaussian_convolution_hasDerivAt_target hs μ z j).deriv]
    rw [integral_sub (weightedI mG z (g0 z)) ((rowI mG₁ z (g1 z)).const_mul a),integral_const_mul]
    rfl
  have fD (z : HeatCoord q) : D z = ∫ y, G₁ (y,z)*v y j-a*G₂ (y,z) ∂μ := by
    dsimp only [D,J]
    rw [(gaussianEffectiveFlux_derivative hs μ j mv iv a z).deriv]
    rw [integral_sub (weightedI mG₁ z (g1 z)) ((rowI mG₂ z (g2 z)).const_mul a),integral_const_mul]
    rfl
  have measAux {g h : HeatCoord q × HeatCoord q → ℝ} (mg : Measurable g) (mh : Measurable h) :
      Measurable (fun z ↦ ∫ y, g (y,z)*v y j-a*h (y,z) ∂μ) :=
    (((mg.mul (mv.comp measurable_fst)).sub (mh.const_mul a)).stronglyMeasurable.integral_prod_left').measurable
  refine ⟨by rw [funext fJ]; exact measAux mG mG₁,by rw [funext fD]; exact measAux mG₁ mG₂,?_⟩
  let A := (∫ y, |v y j| ∂μ)+|a|
  have A0 : 0 ≤ A := add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (abs_nonneg _)
  refine ⟨C*A,c,mul_nonneg hC A0,hc,?_⟩
  intro z
  have core {g h : HeatCoord q × HeatCoord q → ℝ}
      (e₁ : ∀ᵐ y ∂μ, |g (y,z)| ≤ M z) (e₂ : ∀ᵐ y ∂μ, |h (y,z)| ≤ M z) :
      |∫ y, g (y,z)*v y j-a*h (y,z) ∂μ| ≤ M z*A := by
    have compI : Integrable (fun y ↦ M z*(|v y j|+|a|)) μ :=
      (iv.abs.add (integrable_const |a|)).const_mul (M z)
    have H := norm_integral_le_of_norm_le compI
      (f:=fun y ↦ g (y,z)*v y j-a*h (y,z)) (by
        filter_upwards [e₁,e₂] with y hy hz
        change |g (y,z)*v y j-a*h (y,z)| ≤ _
        have l := abs_sub_le (g (y,z)*v y j) 0 (a*h (y,z))
        simp only [sub_zero,zero_sub,abs_neg,abs_mul] at l
        refine l.trans ?_
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
          (by rw [mul_comm (M z)]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)))
    simpa only [Real.norm_eq_abs,integral_const_mul,
      integral_add iv.abs (integrable_const |a|),integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,A] using H
  have eq : M z*A = C*A*((1+heatNormSq z)*Real.exp (-c*heatNormSq z)) := by dsimp [M]; ring
  rw [fJ,fD,← eq]
  exact ⟨core (g0 z) (g1 z),core (g1 z) (g2 z)⟩

#print axioms gaussian_effective_flux_jet_tail
end
end WassersteinHarmonicMapUniqueness
