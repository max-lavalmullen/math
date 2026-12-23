import MathProofs.WassersteinCompactSmoothWeakLimit
import MathProofs.WassersteinTimeMollificationLimit

/-! Given a common compact law support, exact smooth test convergence
and the expanded action bound suffice to remove regularization. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ}
local notation "Y" => Coord q

theorem ambient_endpoint_action_of_smooth_moments
    {L : Set Y} (cL : IsCompact L) (neL : L.Nonempty)
    {I : Type*} {F : Filter I} [F.NeBot] {u v : I → Measure Y}
    [∀ i, IsProbabilityMeasure (u i)] [∀ i, IsProbabilityMeasure (v i)]
    (su : ∀ i, u i Lᶜ = 0) (sv : ∀ i, v i Lᶜ = 0)
    {x y : Measure Y} [IsProbabilityMeasure x] [IsProbabilityMeasure y]
    (sx : x Lᶜ = 0) (sy : y Lᶜ = 0)
    (xu : ∀ f : Y → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ z, f z ∂u i) F (𝓝 (∫ z, f z ∂x)))
    (yv : ∀ f : Y → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ z, f z ∂v i) F (𝓝 (∫ z, f z ∂y)))
    {ε : I → ℝ} (eL : Tendsto ε F (𝓝[>] 0))
    {a b : ℝ} {A : ℝ → ℝ} (iA : Integrable A volume)
    (bound : ∀ᶠ i in F, wassersteinSquared (u i) (v i) ≤
      ENNReal.ofReal ((b-a)*(∫ t in Ioc (a-ε i) (b+ε i), A t))) :
    wassersteinSquared x y ≤ ENNReal.ofReal ((b-a)*(∫ t in Ioc a b, A t)) := by
  let U (i : I) := compactLiftLaw cL (u i) (su i)
  let V (i : I) := compactLiftLaw cL (v i) (sv i)
  let X := compactLiftLaw cL x sx
  let Y₀ := compactLiftLaw cL y sy
  have EU (i : I) : confinedLaw (U i) = u i := confined_compact_lift_law cL _ _
  have EV (i : I) : confinedLaw (V i) = v i := confined_compact_lift_law cL _ _
  have EX : confinedLaw X = x := confined_compact_lift_law cL _ _
  have EY : confinedLaw Y₀ = y := confined_compact_lift_law cL _ _
  have LL : Tendsto U F (𝓝 X) := by
    apply compact_smooth_moments_imply_weak_limit cL
    intro f fs fc
    simpa only [EU,EX] using xu f fs fc
  have LR : Tendsto V F (𝓝 Y₀) := by
    apply compact_smooth_moments_imply_weak_limit cL
    intro f fs fc
    simpa only [EV,EY] using yv f fs fc
  have D := confined_squared_distance_tendsto_of_weak cL neL LL LR
  have limits := ENNReal.continuous_ofReal.continuousAt.tendsto.comp D
  have right := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (((expanded_interval_action_tendsto (a:=a) (b:=b) iA).comp eL).const_mul (b-a))
  rw [← EX,← EY,confined_wassersteinSquared_eq_ofReal cL]
  apply le_of_tendsto_of_tendsto limits right
  filter_upwards [bound] with i hi
  rwa [← EU i,← EV i,confined_wassersteinSquared_eq_ofReal cL] at hi

#print axioms ambient_endpoint_action_of_smooth_moments
end
end WassersteinHarmonicMapUniqueness
