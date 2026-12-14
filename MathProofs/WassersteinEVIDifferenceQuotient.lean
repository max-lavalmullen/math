import MathProofs.WassersteinEVITwoPoint
import MathProofs.WassersteinEntropyComparisonReduction
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Integrate the exact two-point inequality on the same spatial pair
measure used by a nonlocal Dirichlet approximation. The convergence
and normalization of the metric approximation remain separate. -/
open MeasureTheory Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem evi_difference_quotient_integral {X B : Type*} [MeasurableSpace B] {M : Measure B}
    {cost : X → X → ℝ} (symm : ∀ x y, cost x y = cost y x)
    {E : X → ℝ} {S : ℝ → X → X} (h : IntegratedEVI cost E S)
    (contr : ∀ x y : X, ∀ r ≥ 0, cost (S r x) (S r y) ≤ cost x y)
    (dec : ∀ x : X, AntitoneOn (fun t ↦ E (S t x)) (Ici 0))
    {w : B → X} {f g : B → B} {τ : B → ℝ} {δ : ℝ} (hδ : ∀ b, 0 ≤ δ+τ b)
    {χ : B → ℝ} (hχ : 0 ≤ᵐ[M] χ)
    (iNew : Integrable (fun b ↦ χ b*(cost (S (δ+τ (f b)) (w (f b)))
      (S (δ+τ (g b)) (w (g b)))/2)) M)
    (iOld : Integrable (fun b ↦ χ b*(cost (w (f b)) (w (g b))/2)) M)
    (iCross : Integrable (fun b ↦ χ b*((τ (f b)-τ (g b))*
      (E (S (δ+τ (f b)) (w (f b)))-E (S (δ+τ (g b)) (w (g b)))))) M) :
    (∫ b, χ b*(cost (S (δ+τ (f b)) (w (f b))) (S (δ+τ (g b)) (w (g b)))/2) ∂M) +
    (∫ b, χ b*((τ (f b)-τ (g b))*(E (S (δ+τ (f b)) (w (f b)))-
      E (S (δ+τ (g b)) (w (g b))))) ∂M) ≤
    (∫ b, χ b*(cost (w (f b)) (w (g b))/2) ∂M) := by
  rw [← integral_add iNew iCross]
  apply integral_mono_ae (iNew.add iCross) iOld
  filter_upwards [hχ] with b hb
  have e := integrated_evi_two_point_shift symm h contr dec (w (f b)) (w (g b)) (hδ (f b)) (hδ (g b))
  simpa only [mul_add] using mul_le_mul_of_nonneg_left e hb

theorem evi_difference_quotient_limit {I : Type*} {F : Filter I} [F.NeBot]
    {A B C : I → ℝ} {a b c : ℝ} (hA : Tendsto A F (𝓝 a))
    (hB : Tendsto B F (𝓝 b)) (hC : Tendsto C F (𝓝 c))
    (H : ∀ᶠ i in F, A i+B i≤C i) : a+b≤c :=
  le_of_tendsto_of_tendsto (hA.add hB) hC H

#print axioms evi_difference_quotient_integral
#print axioms evi_difference_quotient_limit
end
end WassersteinHarmonicMapUniqueness
