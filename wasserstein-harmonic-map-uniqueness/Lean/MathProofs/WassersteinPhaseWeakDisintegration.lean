import MathProofs.WassersteinGaussianPhaseProbe
import MathProofs.WassersteinWeakDerivativeMollification
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! A weak identity on the actual source-target phase law yields the
corresponding scalar source weak derivative after disintegration. -/
open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ContDiff ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem phase_weak_disintegrate {d q : ℕ} {Ω U : Set (Coord d)}
    (hΩ : MeasurableSet Ω) (hU : MeasurableSet U) (hUΩ : U ⊆ Ω)
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
    (A B : Phase d q → ℝ) (e : Coord d)
    (iA : Integrable (fun p : Phase d q ↦ U.indicator (fun _ ↦ A p) p.1) (phaseMeasure Ω κ))
    (iB : Integrable (fun p : Phase d q ↦ U.indicator (fun _ ↦ B p) p.1) (phaseMeasure Ω κ))
    (hW : ∀ ψ : Coord d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ p, A p*fderiv ℝ ψ p.1 e + B p*ψ p.1 ∂phaseMeasure Ω κ) = 0)
    (a₀ : ℝ) :
    weakDirectionalDerivative volume U e
      (fun x ↦ U.indicator (fun x ↦ ∫ y, A (x,y) ∂κ x) x + Uᶜ.indicator (fun _ ↦ a₀) x)
      (fun x ↦ U.indicator (fun x ↦ ∫ y, B (x,y) ∂κ x) x) := by
  classical
  intro ψ hψ hc hs
  let μ : Measure (Coord d) := volume
  let ν := phaseMeasure Ω κ
  let a : Phase d q → ℝ := fun p ↦ U.indicator (fun _ ↦ A p) p.1
  let b : Phase d q → ℝ := fun p ↦ U.indicator (fun _ ↦ B p) p.1
  let D (x : Coord d) := fderiv ℝ ψ x e
  have dc : Continuous D := (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
    (hψ.continuous_fderiv (by simp))
  obtain ⟨C,hC⟩ := (hc.fderiv_apply ℝ e).exists_bound_of_continuous dc
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuous hψ.continuous
  have mA : Integrable (fun p : Phase d q ↦ a p * D p.1) ν := by
    apply (iA.norm.mul_const C).mono'
      (iA.aestronglyMeasurable.mul (dc.comp continuous_fst).aestronglyMeasurable)
    exact Eventually.of_forall fun p ↦ by
      change ‖a p * D p.1‖ ≤ ‖a p‖*C
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have mB : Integrable (fun p : Phase d q ↦ b p * ψ p.1) ν := by
    apply (iB.norm.mul_const K).mono'
      (iB.aestronglyMeasurable.mul (hψ.continuous.comp continuous_fst).aestronglyMeasurable)
    exact Eventually.of_forall fun p ↦ by
      change ‖b p * ψ p.1‖ ≤ ‖b p‖*K
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)
  have DW (p : Phase d q) : a p * D p.1 + b p * ψ p.1 =
      A p*fderiv ℝ ψ p.1 e + B p*ψ p.1 := by
    by_cases h : p.1 ∈ U
    · simp [a,b,D,h]
    · have ht : p.1 ∉ tsupport ψ := fun j ↦ h (hs j)
      simp [D,fderiv_of_notMem_tsupport ℝ ht,image_eq_zero_of_notMem_tsupport ht]
  have ww := hW ψ hψ hc hs
  simp_rw [← DW] at ww
  change (∫ p, a p * D p.1 + b p * ψ p.1 ∂ν) = 0 at ww
  have eA : (∫ p, a p * D p.1 ∂ν) =
      ∫ x in Ω, (∫ y, a (x,y) ∂κ x) * D x := by
    calc
      _ = ∫ x in Ω, ∫ y, a (x,y) * D x ∂κ x :=
        Measure.integral_compProd mA
      _ = _ := integral_congr_ae (Eventually.of_forall fun x ↦ integral_mul_const (D x) (fun y ↦ a (x,y)))
  have eB : (∫ p, b p * ψ p.1 ∂ν) =
      ∫ x in Ω, (∫ y, b (x,y) ∂κ x) * ψ x := by
    calc
      _ = ∫ x in Ω, ∫ y, b (x,y) * ψ x ∂κ x :=
        Measure.integral_compProd mB
      _ = _ := integral_congr_ae (Eventually.of_forall fun x ↦ integral_mul_const (ψ x) (fun y ↦ b (x,y)))
  have hsum : (∫ p, a p * D p.1 + b p * ψ p.1 ∂ν) =
      (∫ p, a p * D p.1 ∂ν)+(∫ p, b p * ψ p.1 ∂ν) := integral_add mA mB
  rw [hsum,eA,eB,← integral_indicator hΩ,← integral_indicator hΩ] at ww
  have l (x : Coord d) :
      Ω.indicator (fun x ↦ (∫ y, a (x,y) ∂κ x) * D x) x =
      (U.indicator (fun x ↦ ∫ y, A (x,y) ∂κ x) x + Uᶜ.indicator (fun _ ↦ a₀) x) * D x := by
    by_cases hx : x ∈ U
    · simp [a,hx,hUΩ hx]
    · have ht : x ∉ tsupport ψ := fun j ↦ hx (hs j)
      simp [D,fderiv_of_notMem_tsupport ℝ ht]
  have r (x : Coord d) :
      Ω.indicator (fun x ↦ (∫ y, b (x,y) ∂κ x) * ψ x) x =
      U.indicator (fun x ↦ ∫ y, B (x,y) ∂κ x) x * ψ x := by
    by_cases hx : x ∈ U
    · simp [b,hx,hUΩ hx]
    · have ht : x ∉ tsupport ψ := fun j ↦ hx (hs j)
      simp [image_eq_zero_of_notMem_tsupport ht]
  simp_rw [l,r] at ww
  exact eq_neg_of_add_eq_zero_left ww

#print axioms phase_weak_disintegrate
end
end WassersteinHarmonicMapUniqueness
