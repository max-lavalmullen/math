import MathProofs.WassersteinGaussianActualLabel
import MathProofs.WassersteinGaussianEntropyFluxComplete
import MathProofs.WassersteinLabelTargetParts

/-! Exact target integration giving the source derivative of the
actual label square, with no remaining target cutoff hypothesis. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianLabel_target_renorm_drift {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ ν : Measure (HeatCoord q)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (drift : ℝ) {v : HeatCoord q → HeatCoord q} (mv : ∀ j, Measurable (fun y ↦ v y j))
    (iμ : ∀ j, Integrable (fun y ↦ v y j) μ)
    (iM : ∀ j, Integrable (fun y ↦ v y j) (equalMixture μ ν))
    {R : ℝ} (hR : 0 ≤ R) (hμ : ∀ᵐ y ∂μ, heatNormSq y ≤ R)
    (hM : ∀ᵐ y ∂equalMixture μ ν, heatNormSq y ≤ R) :
    let k := gaussianHeatObservation (q:=q) s hs
    let l := mixtureLabel μ ν
    let M := equalMixture μ ν
    let h := observationPredictor k M l
    let H (j : Fin q) (z : HeatCoord q) := deriv (fun t ↦ h (Function.update z j t)) (z j)
    let A (j : Fin q) (z : HeatCoord q) := (1/2:ℝ)*gaussianEffectiveFlux hs μ v drift z j
    let B (j : Fin q) (z : HeatCoord q) := gaussianEffectiveFlux hs M v drift z j
    let dA (j : Fin q) (z : HeatCoord q) := deriv (fun t ↦ A j (Function.update z j t)) (z j)
    let dB (j : Fin q) (z : HeatCoord q) := deriv (fun t ↦ B j (Function.update z j t)) (z j)
    (∫ z, 2*h z*(-∑ j,dA j z)-(h z)^2*(-∑ j,dB j z)) =
      ∑ j, ∫ z, 2*H j z*(A j z-h z*B j z) := by
  intro k l M h H A B dA dB
  have ml : Measurable l := measurable_mixtureLabel _ _
  have hb : ∀ᵐ y ∂M, 0 ≤ l y ∧ l y ≤ 1 := mixtureLabel_bounds _ _
  have mh : Measurable h := observation_predictor_measurable k M ml
  have dh (j : Fin q) (z : HeatCoord q) : HasDerivAt (fun t ↦ h (Function.update z j t)) (H j z) (z j) := by
    have E := gaussian_label_posterior_hasDerivAt hs M ml hb hM z j
    exact E.congr_deriv E.deriv.symm
  have mH (j : Fin q) : Measurable (H j) := by
    have eq : H j = fun z ↦ ((observationPredictor k M (fun y ↦ l y * y j) z -
        h z*observationPredictor k M (fun y ↦ y j) z)/(2*(s:ℝ))) :=
      funext fun z ↦ (gaussian_label_posterior_hasDerivAt hs M ml hb hM z j).deriv
    rw [eq]
    exact ((observation_predictor_measurable k M (ml.mul (measurable_pi_apply j))).sub
      (mh.mul (observation_predictor_measurable k M (measurable_pi_apply j)))).div_const _
  have bH (j : Fin q) (z : HeatCoord q) : |H j z| ≤ Real.sqrt R/(s:ℝ) :=
    gaussian_label_posterior_gradient_bounded hs M ml hb hM j z
  have bh' (z : HeatCoord q) : 0 ≤ h z ∧ h z ≤ 1 := gaussian_label_posterior_bounds hs M ml hb z
  have absh (z : HeatCoord q) : |h z| ≤ 1 := by rw [abs_of_nonneg (bh' z).1]; exact (bh' z).2
  have bound_term (j : Fin q) :
      Integrable (fun z ↦ H j z*A j z) volume ∧
      Integrable (fun z ↦ h z*dA j z) volume ∧
      Integrable (fun z ↦ h z*A j z) volume ∧
      Integrable (fun z ↦ (2*h z*H j z)*B j z) volume ∧
      Integrable (fun z ↦ (h z)^2*dB j z) volume ∧
      Integrable (fun z ↦ (h z)^2*B j z) volume := by
    obtain ⟨mA,mDA,L,a,L0,a0,EA⟩ := gaussian_effective_flux_jet_tail hs μ j (mv j) (iμ j) drift hR hμ
    obtain ⟨mB,mDB,N,b,N0,b0,EB⟩ := gaussian_effective_flux_jet_tail hs M j (mv j) (iM j) drift hR hM
    let f (z : HeatCoord q) := gaussianEffectiveFlux hs μ v drift z j
    let g (z : HeatCoord q) := deriv (fun t ↦ f (Function.update z j t)) (z j)
    have ea (z : HeatCoord q) : A j z = (1/2:ℝ)*f z := rfl
    have eda (z : HeatCoord q) : dA j z = (1/2:ℝ)*g z := by
      have F := gaussianEffectiveFlux_derivative hs μ j (mv j) (iμ j) drift z
      exact ((F.congr_deriv F.deriv.symm).const_mul (1/2:ℝ)).deriv
    have mA' : Measurable (A j) := mA.const_mul _
    have mDA' : Measurable (dA j) := (show dA j = fun z ↦ (1/2:ℝ)*g z from funext eda) ▸ mDA.const_mul _
    have hv0 : 0 ≤ Real.sqrt R/(s:ℝ) := by positivity
    have S (z : HeatCoord q) : 1 ≤ 1+heatNormSq z := by
      nlinarith [show 0 ≤ heatNormSq z from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
    have aux {u w : HeatCoord q → ℝ} (mu : Measurable u) (mw : Measurable w)
        {C K c : ℝ} (C0 : 0 ≤ C) (K0 : 0 ≤ K) (c0 : 0 < c)
        (e : ∀ z, |u z| ≤ C)
        (bw : ∀ z, |w z| ≤ K*((1+heatNormSq z)*Real.exp (-c*heatNormSq z))) :
        Integrable (fun z ↦ u z*w z) volume :=
      integrable_mul_polynomial_gaussian mu mw C0 K0 c0
        (fun z ↦ (e z).trans (le_mul_of_one_le_right C0 (S z))) bw
    have bA (z : HeatCoord q) : |A j z| ≤ ((1/2:ℝ)*L)*((1+heatNormSq z)*Real.exp (-a*heatNormSq z)) := by
      rw [ea,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_assoc]
      exact mul_le_mul_of_nonneg_left (EA z).1 (by norm_num)
    have bdA (z : HeatCoord q) : |dA j z| ≤ ((1/2:ℝ)*L)*((1+heatNormSq z)*Real.exp (-a*heatNormSq z)) := by
      rw [eda,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_assoc]
      exact mul_le_mul_of_nonneg_left (EA z).2 (by norm_num)
    have b₂ (z : HeatCoord q) : |(h z)^2| ≤ 1 := by
      rw [abs_pow]
      simpa using pow_le_pow_left₀ (abs_nonneg _) (absh z) 2
    have bhH (z : HeatCoord q) : |2*h z*H j z| ≤ 2*(Real.sqrt R/(s:ℝ)) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      calc
        _ ≤ (2*1)*(Real.sqrt R/(s:ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (absh z) (by norm_num)) (bH j z) (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    have HL : 0 ≤ (1/2:ℝ)*L := mul_nonneg (by norm_num) L0
    exact ⟨aux (mH j) mA' hv0 HL a0 (bH j) bA,
      aux mh mDA' zero_le_one HL a0 absh bdA,aux mh mA' zero_le_one HL a0 absh bA,
      aux ((mh.const_mul (2:ℝ)).mul (mH j)) mB (by positivity) N0 b0 bhH (fun z ↦ (EB z).1),
      aux (mh.pow_const 2) mDB zero_le_one N0 b0 b₂ (fun z ↦ (EB z).2),
      aux (mh.pow_const 2) mB zero_le_one N0 b0 b₂ (fun z ↦ (EB z).1)⟩
  let term (j : Fin q) (z : HeatCoord q) := 2*h z*(-dA j z)-(h z)^2*(-dB j z)
  have iTerm (j : Fin q) : Integrable (term j) volume := by
    apply (((bound_term j).2.1.const_mul (-2:ℝ)).add (bound_term j).2.2.2.2.1).congr
    exact Eventually.of_forall fun z ↦ by dsimp [term]; ring
  have idv (z : HeatCoord q) : 2*h z*(-∑ j,dA j z)-(h z)^2*(-∑ j,dB j z) = ∑ j,term j z := by
    simp only [term,mul_neg,← Finset.sum_neg_distrib,Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  calc
    _ = ∫ z,∑ j,term j z := integral_congr_ae (Eventually.of_forall idv)
    _ = ∑ j,∫ z,term j z := integral_finset_sum _ (fun j _ ↦ iTerm j)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have HA (z : HeatCoord q) : HasDerivAt (fun t ↦ A j (Function.update z j t)) (dA j z) (z j) := by
        have E := (gaussianEffectiveFlux_derivative hs μ j (mv j) (iμ j) drift z).const_mul (1/2:ℝ)
        exact E.congr_deriv E.deriv.symm
      have HB (z : HeatCoord q) : HasDerivAt (fun t ↦ B j (Function.update z j t)) (dB j z) (z j) := by
        have E := gaussianEffectiveFlux_derivative hs M j (mv j) (iM j) drift z
        exact E.congr_deriv E.deriv.symm
      obtain ⟨i₁,i₂,i₃,i₄,i₅,i₆⟩ := bound_term j
      exact label_target_parts j (dh j) HA HB i₁ i₂ i₃ i₄ i₅ i₆

theorem gaussianLabel_target_renorm {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ ν : Measure (HeatCoord q)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {v : HeatCoord q → HeatCoord q} (mv : ∀ j, Measurable (fun y ↦ v y j))
    (iμ : ∀ j, Integrable (fun y ↦ v y j) μ)
    (iM : ∀ j, Integrable (fun y ↦ v y j) (equalMixture μ ν))
    {R : ℝ} (hR : 0 ≤ R) (hμ : ∀ᵐ y ∂μ, heatNormSq y ≤ R)
    (hM : ∀ᵐ y ∂equalMixture μ ν, heatNormSq y ≤ R) :
    let k := gaussianHeatObservation (q:=q) s hs
    let l := mixtureLabel μ ν
    let M := equalMixture μ ν
    let h := observationPredictor k M l
    let H (j : Fin q) (z : HeatCoord q) := deriv (fun t ↦ h (Function.update z j t)) (z j)
    let A (j : Fin q) (z : HeatCoord q) := (1/2:ℝ)*gaussianEffectiveFlux hs μ v 0 z j
    let B (j : Fin q) (z : HeatCoord q) := gaussianEffectiveFlux hs M v 0 z j
    let dA (j : Fin q) (z : HeatCoord q) := deriv (fun t ↦ A j (Function.update z j t)) (z j)
    let dB (j : Fin q) (z : HeatCoord q) := deriv (fun t ↦ B j (Function.update z j t)) (z j)
    (∫ z, 2*h z*(-∑ j,dA j z)-(h z)^2*(-∑ j,dB j z)) =
      ∑ j, ∫ z, 2*H j z*(A j z-h z*B j z) := by
  exact gaussianLabel_target_renorm_drift hs μ ν 0 mv iμ iM hR hμ hM

#print axioms gaussianLabel_target_renorm_drift
#print axioms gaussianLabel_target_renorm
end
end WassersteinHarmonicMapUniqueness
