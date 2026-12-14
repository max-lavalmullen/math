import MathProofs.WassersteinHeatEntropyTargetParts

/-! The two target integrations by parts yielding the exact source
renormalization flux (2\nabla h\cdot(J_p-hJ_r)). -/
open MeasureTheory Set Filter
open scoped BigOperators
namespace WassersteinHarmonicMapUniqueness

theorem label_target_parts {q : ℕ} (j : Fin q)
    {h dh A B dA dB : HeatCoord q → ℝ}
    (hh : ∀ z, HasDerivAt (fun u ↦ h (Function.update z j u)) (dh z) (z j))
    (ha : ∀ z, HasDerivAt (fun u ↦ A (Function.update z j u)) (dA z) (z j))
    (hb : ∀ z, HasDerivAt (fun u ↦ B (Function.update z j u)) (dB z) (z j))
    (i₁ : Integrable (fun z ↦ dh z*A z) volume)
    (i₂ : Integrable (fun z ↦ h z*dA z) volume)
    (i₃ : Integrable (fun z ↦ h z*A z) volume)
    (i₄ : Integrable (fun z ↦ (2*h z*dh z)*B z) volume)
    (i₅ : Integrable (fun z ↦ (h z)^2*dB z) volume)
    (i₆ : Integrable (fun z ↦ (h z)^2*B z) volume) :
    (∫ z, 2*h z*(-dA z)-(h z)^2*(-dB z)) =
      ∫ z, 2*dh z*(A z-h z*B z) := by
  have H₁ (z : HeatCoord q) : HasLineDerivAt ℝ h (dh z) z (Pi.single j 1) :=
    lineDerivAt_of_coordinate_update (hh z)
  have H₂ (z : HeatCoord q) : HasLineDerivAt ℝ (fun y ↦ (h y)^2) (2*h z*dh z) z (Pi.single j 1) := by
    apply lineDerivAt_of_coordinate_update
    convert (hh z).pow 2 using 1
    simp only [Function.update_eq_self]
    ring
  have A₁ := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) i₁ i₂ i₃ H₁
    (fun z ↦ lineDerivAt_of_coordinate_update (ha z))
  have A₂ := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) i₄ i₅ i₆ H₂
    (fun z ↦ lineDerivAt_of_coordinate_update (hb z))
  simp only [ContinuousLinearMap.mul_apply'] at A₁ A₂
  calc
    _ = ∫ z, (-2:ℝ)*(h z*dA z)+(h z)^2*dB z :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
    _ = (-2:ℝ)*(∫ z,h z*dA z)+(∫ z,(h z)^2*dB z) := by
      have E : (∫ z, (-2:ℝ)*(h z*dA z)+(h z)^2*dB z) =
          (∫ z, (-2:ℝ)*(h z*dA z))+(∫ z,(h z)^2*dB z) :=
        integral_add (i₂.const_mul (-2)) i₅
      rw [E,integral_const_mul]
    _ = (2:ℝ)*(∫ z,dh z*A z)-(∫ z,(2*h z*dh z)*B z) := by rw [A₁,A₂]; ring
    _ = ∫ z, 2*(dh z*A z)-(2*h z*dh z)*B z := by
      have E : (∫ z, 2*(dh z*A z)-(2*h z*dh z)*B z) =
          (∫ z, 2*(dh z*A z))-(∫ z,(2*h z*dh z)*B z) :=
        integral_sub (i₁.const_mul (2:ℝ)) i₄
      rw [E,integral_const_mul]
    _ = _ := integral_congr_ae (Eventually.of_forall fun z ↦ by ring)

#print axioms label_target_parts
end WassersteinHarmonicMapUniqueness
