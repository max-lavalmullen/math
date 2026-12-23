import MathProofs.WassersteinGaussianLabelTimeDerivative
import MathProofs.WassersteinGaussianLabelTargetRenorm

/-! Actual heat dissipation of the label-square statistic. The two
convolved heat equations, pointwise quotient identity and justified
target integration by parts give the exact factor and sign. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def realHeatLabelDissipation {q : ℕ} (μ ν : Measure (HeatCoord q)) (t : ℝ) : ℝ :=
  ∑ j : Fin q, ∫ z, realHeatDensity (equalMixture μ ν) t z *
    (deriv (fun w ↦ realHeatLabelRatio μ ν t (Function.update z j w)) (z j))^2

theorem realHeatLabelStatistic_heatDissipation {q : ℕ} (μ ν : Measure (HeatCoord q))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 ≤ R) (hμ : ∀ᵐ y ∂μ, heatNormSq y ≤ R)
    (hM : ∀ᵐ y ∂equalMixture μ ν, heatNormSq y ≤ R)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (realHeatLabelStatistic μ ν) (-2*realHeatLabelDissipation μ ν t) t := by
  let s := Real.toNNReal t
  have hs : s ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  let k := gaussianHeatObservation (q:=q) s hs
  let M := equalMixture μ ν
  let ρ := observationDensity k M
  let p (z : HeatCoord q) := (1/2:ℝ)*observationDensity k μ z
  let h := observationPredictor k M (mixtureLabel μ ν)
  let H (j : Fin q) (z : HeatCoord q) := deriv (fun w ↦ h (Function.update z j w)) (z j)
  let w : HeatCoord q → HeatCoord q := fun _ ↦ 0
  let A (j : Fin q) (z : HeatCoord q) := (1/2:ℝ)*gaussianEffectiveFlux hs μ w (-1) z j
  let B (j : Fin q) (z : HeatCoord q) := gaussianEffectiveFlux hs M w (-1) z j
  let dA (j : Fin q) (z : HeatCoord q) := deriv (fun u ↦ A j (Function.update z j u)) (z j)
  let dB (j : Fin q) (z : HeatCoord q) := deriv (fun u ↦ B j (Function.update z j u)) (z j)
  have eq1 : realHeatDensity μ t = observationDensity k μ :=
    funext fun z ↦ realHeatDensity_eq_observation μ ht z
  have eqM : realHeatDensity M t = ρ :=
    funext fun z ↦ realHeatDensity_eq_observation M ht z
  have eqh : realHeatLabelRatio μ ν t = h :=
    funext fun z ↦ realHeatLabelRatio_eq_posterior μ ν ht z
  have aE (j : Fin q) (z : HeatCoord q) :
      A j z = (1/2:ℝ)*deriv (fun u ↦ observationDensity k μ (Function.update z j u)) (z j) := by
    simp only [A,gaussianEffectiveFlux,w,Pi.zero_apply,observationFlux,mul_zero,integral_zero,
      neg_mul,one_mul,zero_sub,neg_neg,k]
  have bE (j : Fin q) (z : HeatCoord q) :
      B j z = deriv (fun u ↦ ρ (Function.update z j u)) (z j) := by
    simp only [B,gaussianEffectiveFlux,w,Pi.zero_apply,observationFlux,mul_zero,integral_zero,
      neg_mul,one_mul,zero_sub,neg_neg,ρ,k]
  have prodH (z : HeatCoord q) : p z = h z*ρ z := by
    rw [show h z = p z/ρ z from gaussianActualLabel_posterior hs μ ν z]
    exact (div_mul_cancel₀ _ (gaussianMass_positive hs M z).ne').symm
  have key (j : Fin q) (z : HeatCoord q) : A j z-h z*B j z = ρ z*H j z := by
    have D := (gaussian_label_posterior_hasDerivAt hs M (measurable_mixtureLabel _ _)
      (mixtureLabel_bounds μ ν) hM z j)
    have DH : HasDerivAt (fun w ↦ h (Function.update z j w)) (H j z) (z j) :=
      D.congr_deriv D.deriv.symm
    have G := gaussian_convolution_hasDerivAt_target hs M z j
    have BG : HasDerivAt (fun w ↦ ρ (Function.update z j w)) (B j z) (z j) := by
      rw [bE]
      exact G.congr_deriv G.deriv.symm
    have P := (gaussian_convolution_hasDerivAt_target hs μ z j)
    have AP : HasDerivAt (fun w ↦ p (Function.update z j w)) (A j z) (z j) := by
      rw [aE]
      exact (P.congr_deriv P.deriv.symm).const_mul (1/2:ℝ)
    have J := (DH.mul BG).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ prodH (Function.update z j u))
    rw [Function.update_eq_self] at J
    linarith [AP.unique J]
  have Db (z : HeatCoord q) : realHeatDensityTimeDeriv M t z = ∑ j,dB j z := by
    rw [realHeatDensityTimeDeriv_eq_laplacian M ht z,eqM]
    simp only [dB,bE,Function.update_idem,Function.update_self]
  have Da (z : HeatCoord q) : (1/2:ℝ)*realHeatDensityTimeDeriv μ t z = ∑ j,dA j z := by
    rw [realHeatDensityTimeDeriv_eq_laplacian μ ht z,eq1,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [dA]
    simp_rw [aE,Function.update_idem,Function.update_self]
    have D := gaussian_convolution_second_derivative hs μ z j
    exact ((D.congr_deriv D.deriv.symm).const_mul (1/2:ℝ)).deriv.symm
  have W := gaussianLabel_target_renorm_drift hs μ ν (-1) (v:=w)
    (fun _ ↦ measurable_const) (fun _ ↦ integrable_const _) (fun _ ↦ integrable_const _) hR hμ hM
  change (∫ z, 2*h z*(-∑ j,dA j z)-(h z)^2*(-∑ j,dB j z)) =
    ∑ j,∫ z, 2*H j z*(A j z-h z*B j z) at W
  have rhs : (∑ j,∫ z,2*H j z*(A j z-h z*B j z)) = 2*realHeatLabelDissipation μ ν t := by
    rw [realHeatLabelDissipation,eqM,eqh,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ by
      change 2*H j z*(A j z-h z*B j z) = 2*(ρ z*(H j z)^2)
      rw [key]
      ring
  have lhs : (∫ z, 2*h z*(-∑ j,dA j z)-(h z)^2*(-∑ j,dB j z)) =
    -(∫ z,h z*realHeatDensityTimeDeriv μ t z-(h z)^2*realHeatDensityTimeDeriv M t z) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ by
      change 2*h z*(-∑ j,dA j z)-(h z)^2*(-∑ j,dB j z) =
        -(h z*realHeatDensityTimeDeriv μ t z-(h z)^2*realHeatDensityTimeDeriv M t z)
      rw [← Da,← Db]
      ring
  rw [lhs,rhs] at W
  have TD := realHeatLabelStatistic_hasDerivAt μ ν hR hμ hM ht
  dsimp only at TD
  rw [eqh] at TD
  exact TD.congr_deriv (by linarith)

#print axioms realHeatLabelStatistic_heatDissipation
end
end WassersteinHarmonicMapUniqueness
