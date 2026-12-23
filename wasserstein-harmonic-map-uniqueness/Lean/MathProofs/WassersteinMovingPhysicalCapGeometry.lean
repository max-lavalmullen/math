import MathProofs.WassersteinPhysicalCapInwardGeometry
import MathProofs.WassersteinRigidGraphProjectedSurface

/-! A fixed compact test support fits into every sufficiently late
moving graph cap. Its energy cutoff fits one common original large cap;
the limiting horizontal base still lies in a uniformly wider cap. -/
open Set Metric Filter
open scoped Topology NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => SourceEuclidean d
local notation "J" => (Fin d → ℝ)

theorem coordOfLp_one_lipschitz : LipschitzWith 1 (WithLp.ofLp : X → J) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  change ‖WithLp.ofLp (x-y)‖ ≤ ‖x-y‖
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le (x-y))

theorem rigid_rellich_graph_slope_dist
    (i : Fin (d+1)) (T : E ≃ₗᵢ[ℝ] E) (a : E) {g : X → ℝ} {L : ℝ≥0}
    (gl : LipschitzWith L g) (x x₀ : X) :
    dist (rigidRellichGraph i T a g x) (rigidRellichGraph i T a g x₀) ≤
      (1+(L:ℝ))*dist x x₀ := by
  let A := rellichVerticalSplit i
  rw [rigidRellichGraph,rigidRellichGraph,(sobRigidHomeomorph_isometry T a).dist_eq]
  change dist (A (x,g x)) (A (x₀,g x₀)) ≤ _
  rw [dist_eq_norm (A (x,g x)),← A.map_sub]
  have h := split_norm_le_sum i (x-x₀) (g x-g x₀)
  change ‖A ((x,g x)-(x₀,g x₀))‖ ≤ _
  refine h.trans ?_
  rw [← dist_eq_norm, ← Real.dist_eq]
  exact (add_le_add_left (gl.dist_le_mul x x₀) _).trans_eq (by ring)

theorem moving_physical_cap_nesting {Y : Type*} [PseudoMetricSpace Y]
    {c : Y} {cj : ℕ → Y} (tc : Tendsto cj atTop (𝓝 c)) {r : ℝ} (r0 : 0 < r) :
    ∀ᶠ j in atTop,
      closedBall c (2*r) ⊆ closedBall (cj j) (4*r) ∧
      closedBall (cj j) (16*r) ⊆ closedBall c (32*r) ∧
      ∀ R : ℝ, ball (cj j) R ⊆ ball c (R+r) := by
  filter_upwards [Metric.tendsto_nhds.mp tc r r0] with j hj
  have hj' := hj
  rw [dist_comm] at hj'
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have bx : dist x c ≤ 2*r := hx
    exact (dist_triangle x c (cj j)).trans (by linarith only [bx,hj',r0])
  · intro x hx
    have bx : dist x (cj j) ≤ 16*r := hx
    exact (dist_triangle x (cj j) c).trans (by linarith only [bx,hj,r0])
  · intro R x hx
    have bx : dist x (cj j) < R := hx
    exact (dist_triangle x (cj j) c).trans_lt (by linarith only [bx,hj])

#print axioms coordOfLp_one_lipschitz
#print axioms rigid_rellich_graph_slope_dist
#print axioms moving_physical_cap_nesting
end
end WassersteinHarmonicMapUniqueness
