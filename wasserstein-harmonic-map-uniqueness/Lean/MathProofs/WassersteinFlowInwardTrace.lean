import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! Moving-time contractions preserve inward boundary traces, including
the limiting time zero. This is the metric step in the bounded-energy
EVI comparison, independent of construction of the particular flow. -/
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace WassersteinHarmonicMapUniqueness

variable {Y : Type*} [PseudoMetricSpace Y] {I : Type*}

theorem moving_time_flow_trace {l : Filter I} {S : ℝ → Y → Y} {t : I → ℝ}
    {w : I → Y} {g : Y} {δ : ℝ}
    (wlim : Tendsto w l (𝓝 g)) (orbit : Tendsto (fun i ↦ S (t i) g) l (𝓝 (S δ g)))
    (contract : ∀ᶠ i in l, dist (S (t i) (w i)) (S (t i) g) ≤ dist (w i) g) :
    Tendsto (fun i ↦ S (t i) (w i)) l (𝓝 (S δ g)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have bound : Tendsto (fun i ↦ dist (w i) g + dist (S (t i) g) (S δ g)) l (𝓝 0) := by
    simpa only [add_zero] using (tendsto_iff_dist_tendsto_zero.mp wlim).add
      (tendsto_iff_dist_tendsto_zero.mp orbit)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound
    (Eventually.of_forall fun _ ↦ dist_nonneg)
    (contract.mono fun i hi ↦ (dist_triangle _ (S (t i) g) _).trans (add_le_add_right hi _))

theorem inward_shift_flow_trace {l : Filter I} {S : ℝ → Y → Y} {φ : I → ℝ}
    {w : I → Y} {g : Y} {δ : ℝ}
    (wlim : Tendsto w l (𝓝 g)) (φlim : Tendsto φ l (𝓝 0))
    (nonneg : ∀ᶠ i in l, 0 ≤ φ i) (δ₀ : 0 ≤ δ)
    (orbit : ContinuousWithinAt (fun r ↦ S r g) (Ici δ) δ)
    (contract : ∀ r : ℝ, 0 ≤ r → ∀ x y, dist (S r x) (S r y) ≤ dist x y) :
    Tendsto (fun i ↦ S (δ + φ i) (w i)) l (𝓝 (S δ g)) := by
  have time : Tendsto (fun i ↦ δ + φ i) l (𝓝[Ici δ] δ) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,nonneg.mono fun _ h ↦ ?_⟩
    · simpa only [add_zero] using (tendsto_const_nhds (x := δ)).add φlim
    · exact le_add_of_nonneg_right h
  exact moving_time_flow_trace wlim (orbit.tendsto.comp time)
    (nonneg.mono fun i h ↦ contract (δ + φ i) (add_nonneg δ₀ h) (w i) g)

theorem inward_shift_energy_trace
    {l : Filter I} {S : ℝ → Y → Y} {φ : I → ℝ} {w : I → Y} {g : Y} {δ : ℝ}
    {energy : Y → ℝ} {C : ℝ}
    (shift : Tendsto (fun i ↦ S (δ + φ i) (w i)) l (𝓝 (S δ g)))
    (energyBound : ∀ᶠ i in l, |energy (S (δ + φ i) (w i)) - energy (S δ g)| ≤
      C * dist (S (δ + φ i) (w i)) (S δ g)) :
    Tendsto (fun i ↦ energy (S (δ + φ i) (w i))) l (𝓝 (energy (S δ g))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have bound : Tendsto (fun i ↦ C * dist (S (δ + φ i) (w i)) (S δ g)) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul
      (tendsto_iff_dist_tendsto_zero.mp shift)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound
    (Eventually.of_forall fun _ ↦ dist_nonneg)
    (energyBound.mono fun _ h ↦ by simpa only [Real.dist_eq] using h)

theorem shifted_flow_two_point_bound {S : ℝ → Y → Y} {δ : ℝ} {L : ℝ≥0}
    (δ₀ : 0 ≤ δ) (t s : ℝ) (t₀ : 0 ≤ t) (s₀ : 0 ≤ s) (x y : Y)
    (contract : ∀ r : ℝ, 0 ≤ r → ∀ u v, dist (S r u) (S r v) ≤ dist u v)
    (orbit : LipschitzOnWith L (fun r ↦ S r y) (Ici δ)) :
    dist (S (δ+t) x) (S (δ+s) y) ≤ dist x y + L * |t-s| := by
  have R := orbit.dist_le_mul (x := δ+t) (y := δ+s)
    (show δ+t ∈ Ici δ from le_add_of_nonneg_right t₀)
    (show δ+s ∈ Ici δ from le_add_of_nonneg_right s₀)
  rw [Real.dist_eq, show δ+t-(δ+s) = t-s by ring] at R
  exact (dist_triangle _ (S (δ+t) y) _).trans
    (add_le_add (contract (δ+t) (add_nonneg δ₀ t₀) x y) R)

#print axioms inward_shift_flow_trace
#print axioms inward_shift_energy_trace
#print axioms shifted_flow_two_point_bound
end WassersteinHarmonicMapUniqueness
