import MathProofs.WassersteinEulerMeshWeakError
import Mathlib.Topology.MetricSpace.Bounded

/-! All Euler particles from a common compact ball remain in a single
larger compact ball, independently of the time mesh. -/
open MeasureTheory Set Filter Function
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ}
local notation "Y" => Coord q
local notation "P" => (ℝ×Y)

theorem euler_mesh_particle_displacement {V : P → Y} (t : ℕ → ℝ)
    {n : ℕ} (mono : ∀ i < n, t i ≤ t (i+1)) {M : ℝ}
    (bd : ∀ i < n, ∀ z, ‖V (t i,z)‖ ≤ M) (x : Y) :
    ∀ i ≤ n, ‖eulerMeshPoint V t x i-x‖ ≤ M*(t i-t 0) := by
  intro i
  induction i with
  | zero => intro _; simp [eulerMeshPoint]
  | succ i ih =>
    intro hi
    have h0 : 0 ≤ t (i+1)-t i := sub_nonneg.mpr (mono i hi)
    let z := eulerMeshPoint V t x i
    change ‖(z+(t (i+1)-t i) • V (t i,z))-x‖ ≤ _
    rw [show z+(t (i+1)-t i) • V (t i,z)-x =
        (z-x)+(t (i+1)-t i) • V (t i,z) by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg h0]
    exact (add_le_add (ih (Nat.le_of_succ_le hi))
      (mul_le_mul_of_nonneg_left (bd i hi z) h0)).trans_eq (by ring)

theorem euler_mesh_particle_map_continuous {V : P → Y} (cV : Continuous V)
    (t : ℕ → ℝ) (n : ℕ) : Continuous (fun x : Y ↦ eulerMeshPoint V t x n) := by
  induction n with
  | zero => exact continuous_id
  | succ i ih =>
    exact ih.add (continuous_const.smul (cV.comp (continuous_const.prodMk ih)))

theorem euler_mesh_pushforward_ball {V : P → Y} (cV : Continuous V)
    (t : ℕ → ℝ) {n : ℕ} (mono : ∀ i < n, t i ≤ t (i+1)) {M R : ℝ}
    (bd : ∀ i < n, ∀ z, ‖V (t i,z)‖ ≤ M) (μ : Measure Y)
    (sup : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) :
    ∀ᵐ x ∂(μ.map (fun x ↦ eulerMeshPoint V t x n)),
      x ∈ Metric.closedBall 0 (R+M*(t n-t 0)) := by
  have mf := (euler_mesh_particle_map_continuous cV t n).measurable
  apply (ae_map_iff mf.aemeasurable Metric.isClosed_closedBall.measurableSet).mpr
  filter_upwards [sup] with x hx
  simp only [Metric.mem_closedBall,dist_zero_right] at hx ⊢
  calc
    _ = ‖(eulerMeshPoint V t x n-x)+x‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans
      ((add_le_add (euler_mesh_particle_displacement t mono bd x n le_rfl) hx).trans_eq (add_comm _ _))

#print axioms euler_mesh_particle_displacement
#print axioms euler_mesh_particle_map_continuous
#print axioms euler_mesh_pushforward_ball
end
end WassersteinHarmonicMapUniqueness
