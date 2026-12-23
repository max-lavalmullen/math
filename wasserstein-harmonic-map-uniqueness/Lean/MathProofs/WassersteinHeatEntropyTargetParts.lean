import MathProofs.WassersteinHeatFluxConditional
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Boundary-free target integration by parts for the actual entropy
multiplier, including the cutoff derivative term that must vanish. -/
open ContinuousLinearMap MeasureTheory Filter Set
open scoped ContDiff NNReal ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem lineDerivAt_of_coordinate_update {q : ℕ} {f : HeatCoord q → ℝ}
    {z : HeatCoord q} {j : Fin q} {r : ℝ}
    (h : HasDerivAt (fun t ↦ f (Function.update z j t)) r (z j)) :
    HasLineDerivAt ℝ f r z (Pi.single j 1) := by
  classical
  rw [HasLineDerivAt]
  have d : HasDerivAt (fun t : ℝ ↦ z j+t) 1 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_add (z j)
  have H : HasDerivAt (fun t ↦ f (Function.update z j t)) r (z j+0) := by simpa using h
  have D := H.comp (0:ℝ) d
  convert D using 1
  · funext t
    congr 1
    ext i
    by_cases hi : i=j
    · subst i
      simp [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same, add_comm]
    · simp [Function.update_of_ne hi,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne hi]
  · simp

theorem entropy_multiplier_target_parts {q : ℕ} (j : Fin q)
    {ρ J ρlog' J' χ : HeatCoord q → ℝ}
    (hρ : ∀ z, 0 < ρ z)
    (hdρ : ∀ z, HasDerivAt (fun u ↦ Real.log (ρ (Function.update z j u))) (ρlog' z) (z j))
    (hdJ : ∀ z, HasDerivAt (fun u ↦ J (Function.update z j u)) (J' z) (z j))
    (hχ : Differentiable ℝ χ)
    (I₁ : Integrable (fun z ↦ (χ z*ρlog' z +
       fderiv ℝ χ z (Pi.single j 1)*(1+Real.log (ρ z)))*J z) volume)
    (I₂ : Integrable (fun z ↦ χ z*(1+Real.log (ρ z))*J' z) volume)
    (I₃ : Integrable (fun z ↦ χ z*(1+Real.log (ρ z))*J z) volume) :
    (∫ z, χ z*(1+Real.log (ρ z))*(-J' z)) =
      ∫ z, (χ z*ρlog' z +
        fderiv ℝ χ z (Pi.single j 1)*(1+Real.log (ρ z)))*J z := by
  let D (z : HeatCoord q) := fderiv ℝ χ z (Pi.single j 1)
  let F (z : HeatCoord q) := χ z*(1+Real.log (ρ z))
  let F' (z : HeatCoord q) := χ z*ρlog' z + D z*(1+Real.log (ρ z))
  have hF (z : HeatCoord q) : HasLineDerivAt ℝ F (F' z) z (Pi.single j 1) := by
    have A := ((hχ z).hasFDerivAt).hasLineDerivAt (Pi.single j 1)
    have B := lineDerivAt_of_coordinate_update (f := fun y ↦ Real.log (ρ y)) (z := z) (j := j) (hdρ z)
    rw [HasLineDerivAt] at A B ⊢
    have H := A.mul (B.const_add 1)
    simpa only [zero_smul,add_zero,F,F',D,add_comm] using H
  have H := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) I₁ I₂ I₃ hF
    (fun z ↦ lineDerivAt_of_coordinate_update (hdJ z))
  simp only [ContinuousLinearMap.mul_apply'] at H
  simp_rw [mul_neg,integral_neg]
  rw [H,neg_neg]

#print axioms lineDerivAt_of_coordinate_update
#print axioms entropy_multiplier_target_parts
end
end WassersteinHarmonicMapUniqueness
