import MathProofs.WassersteinMovingPhysicalCapGeometry
import MathProofs.WassersteinRationalSurfaceCaps
import MathProofs.WassersteinRigidDomainReplacement

/-! Compute the horizontal center of an original boundary cap, produce
the common footprint required by smooth inner exhaustion, and identify
the limiting graph with the actual original frontier there. -/
open Set Metric
open scoped NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "J" => (Fin d → ℝ)
local notation "E" => SourceEuclidean (d+1)

def coordinateToEuclidean (d : ℕ) : (Fin d → ℝ) ≃L[ℝ] SourceEuclidean d :=
  (PiLp.continuousLinearEquiv 2 ℝ (β:=fun _ : Fin d => ℝ)).symm

def rigidPatchFootprintConstant (d : ℕ) (L : ℝ≥0) : ℝ :=
  (1+(L:ℝ))*(‖(coordinateToEuclidean d).toContinuousLinearMap‖+1)

theorem rigidPatchFootprintConstant_pos (d : ℕ) (L : ℝ≥0) :
    0 < rigidPatchFootprintConstant d L := by unfold rigidPatchFootprintConstant; positivity

set_option maxHeartbeats 1900000 in
theorem fixed_rigid_graph_footprint
    {Ω : Set E} (oΩ : IsOpen Ω) {y : E} (hy : y ∈ frontier Ω)
    {R : ℝ} (R0 : 0 < R) (i : Fin (d+1)) (T : E ≃ₗᵢ[ℝ] E) (a : E)
    {g : J → ℝ} {L : ℝ≥0} (gl : LipschitzWith L g)
    (chart : Ω ∩ ball y R = sobRigidEpigraph i T a g ∩ ball y R) :
    let c₀ := ((sobRigidChart i T a).symm y).1
    let x₀ := coordinateToEuclidean d c₀
    let G : X → E := rigidRellichGraph i T a (g ∘ WithLp.ofLp)
    (G x₀ = y) ∧
    (∀ c ∈ closedBall c₀ (R/(2*rigidPatchFootprintConstant d L)),
      replacementChart i T a (c,g c) ∈ ball y R) ∧
    ∀ x : X, dist x x₀ < R/(1+(L:ℝ)) → G x ∈ frontier Ω := by
  dsimp only
  let A := sobRigidChart i T a
  let C := coordinateToEuclidean d
  let c₀ := (A.symm y).1
  let x₀ := C c₀
  let G : X → E := rigidRellichGraph i T a (g ∘ WithLp.ofLp)
  have cg : (A.symm y).2 = g c₀ := rigid_boundary_graph_value oΩ isOpen_ball i T a
    gl.continuous chart hy (mem_ball_self R0)
  have Gmap (c : J) : G (C c) = A (c,g c) := rfl
  have cp : (c₀,g c₀) = A.symm y := Prod.ext rfl cg.symm
  have center : G x₀ = y := by rw [show x₀ = C c₀ from rfl,Gmap,cp,A.apply_symm_apply]
  have gLip : LipschitzWith L (g ∘ (WithLp.ofLp : X → J)) := by
    simpa only [mul_one] using gl.comp (coordOfLp_one_lipschitz (d:=d))
  have gdist (x : X) : dist (G x) y ≤ (1+(L:ℝ))*dist x x₀ := by
    rw [← center]
    exact rigid_rellich_graph_slope_dist i T a gLip x x₀
  have l0 : 0 < 1+(L:ℝ) := by positivity
  refine ⟨center,?_,?_⟩
  · intro c hc
    change A (c,g c) ∈ ball y R
    rw [← Gmap]
    have normD : dist (C c) x₀ ≤ ‖C.toContinuousLinearMap‖*dist c c₀ := by
      rw [dist_eq_norm,dist_eq_norm,← map_sub]
      exact C.toContinuousLinearMap.le_opNorm _
    have D0 : 0 ≤ rigidPatchFootprintConstant d L := (rigidPatchFootprintConstant_pos d L).le
    have hd' : dist (G (C c)) y ≤ rigidPatchFootprintConstant d L * dist c c₀ := by
      refine (gdist (C c)).trans ((mul_le_mul_of_nonneg_left normD l0.le).trans ?_)
      unfold rigidPatchFootprintConstant
      simp only [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg) l0.le
    have hm := hd'.trans (mul_le_mul_of_nonneg_left (show dist c c₀ ≤ _ from hc) D0)
    have e : rigidPatchFootprintConstant d L * (R/(2*rigidPatchFootprintConstant d L)) = R/2 := by
      field_simp [(rigidPatchFootprintConstant_pos d L).ne']; ring
    rw [e] at hm
    exact hm.trans_lt (half_lt_self R0)
  · intro x hx
    have m : G x ∈ ball y R := by
      have t := (gdist x).trans_lt (mul_lt_mul_of_pos_left hx l0)
      rwa [show (1+(L:ℝ))*(R/(1+(L:ℝ))) = R by field_simp [l0.ne']] at t
    have h := congrArg G (C.apply_symm_apply x)
    rw [Gmap] at h
    change G x ∈ frontier Ω
    exact h ▸ rigid_graph_point_frontier oΩ isOpen_ball i T a g chart (C.symm x) (h.symm ▸ m)

#print axioms fixed_rigid_graph_footprint
end
end WassersteinHarmonicMapUniqueness
