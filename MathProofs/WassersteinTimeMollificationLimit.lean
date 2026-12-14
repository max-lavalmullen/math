import MathProofs.WassersteinTimeAverageAction
import MathProofs.WassersteinConfinedMetric

/-! A sharp dynamic upper bound for time-regularized paths passes to
the true compact endpoint laws, with no excess boundary-time action. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}
local notation "P" => ProbabilityMeasure K

theorem confined_squared_distance_tendsto_of_weak (hK : IsCompact K) (neK : K.Nonempty)
    {I : Type*} {l : Filter I} {u v : I → P} {a b : P}
    (uL : Tendsto u l (𝓝 a)) (vL : Tendsto v l (𝓝 b)) :
    Tendsto (fun i ↦ confinedProbabilityDist (u i) (v i)^2) l
      (𝓝 (confinedProbabilityDist a b^2)) := by
  letI : MetricSpace P := confinedWassersteinMetric hK neK
  have C : Tendsto (fun p : P×P ↦ dist p.1 p.2) (𝓝 (a,b)) (𝓝 (dist a b)) :=
    continuous_dist.tendsto (a,b)
  exact (C.comp (uL.prodMk_nhds vL)).pow 2

theorem confined_endpoint_action_of_time_mollified (hK : IsCompact K) (neK : K.Nonempty)
    {I : Type*} {l : Filter I} [l.NeBot] {u v : I → P} {x y : P}
    (uL : Tendsto u l (𝓝 x)) (vL : Tendsto v l (𝓝 y))
    {ε : I → ℝ} (εL : Tendsto ε l (𝓝[>] 0))
    (η : I → Measure ℝ) [∀ i, IsProbabilityMeasure (η i)]
    (ηS : ∀ᶠ i in l, ∀ᵐ t ∂η i, t ∈ Icc (-ε i) (ε i))
    {a b : ℝ} (hab : a ≤ b) {A : ℝ → ℝ} (mA : Measurable A)
    (nA : ∀ t, 0 ≤ A t) (iA : Integrable A volume)
    (regular_bound : ∀ᶠ i in l,
      confinedProbabilityDist (u i) (v i)^2 ≤
        (b-a)*(∫ t in Ioc a b, ∫ w, A (t-w) ∂η i)) :
    confinedProbabilityDist x y^2 ≤ (b-a)*(∫ t in Ioc a b, A t) := by
  have L := confined_squared_distance_tendsto_of_weak hK neK uL vL
  have R := ((expanded_interval_action_tendsto (a:=a) (b:=b) iA).comp εL).const_mul (b-a)
  apply le_of_tendsto_of_tendsto L R
  filter_upwards [regular_bound,ηS] with i h hs
  exact h.trans (mul_le_mul_of_nonneg_left
    (time_average_action_le_expanded (η i) hab hs mA nA iA) (sub_nonneg.mpr hab))

#print axioms confined_squared_distance_tendsto_of_weak
#print axioms confined_endpoint_action_of_time_mollified
end
end WassersteinHarmonicMapUniqueness
