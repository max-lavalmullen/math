import MathProofs.WassersteinSmoothGraphLocalExtension
import MathProofs.WassersteinRellichNestedCapCutoffs

/-! Recenter before multiplying by the shrinking cutoff. The new graph
has a first derivative bound independent of the cap radius and of the
height of the graph, while the Lipschitz derivative bound can vary. -/
open Set Filter Metric InnerProductSpace ContinuousLinearMap
open scoped ContDiff NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d

set_option maxHeartbeats 1700000 in
theorem uniform_slope_smooth_graph_extension :
    ∃ A > (0:ℝ), ∀ {g : X → ℝ}, ContDiff ℝ ∞ g → ∀ {L : ℝ≥0},
      LipschitzWith L g → ∀ (x₀ : X) {r : ℝ}, 0 < r →
      ∃ h : X → ℝ, ContDiff ℝ ∞ h ∧ EqOn h g (closedBall x₀ r) ∧
        (∀ x, ‖fderiv ℝ h x‖ ≤ A*(L:ℝ)) ∧
        ∃ M : ℝ≥0, LipschitzWith M (fderiv ℝ h) := by
  obtain ⟨C,C0,ex⟩ := shrinkingRadialCutoff_fderiv_bound (d:=d)
  refine ⟨2*C+1,by positivity,?_⟩
  intro g gs L gl x₀ r r0
  let χ (x : X) := shrinkingRadialCutoff (2*r) (x-x₀)
  let H := Homeomorph.subRight x₀
  have rp : 0 < 2*r := by positivity
  have χs : ContDiff ℝ ∞ χ := (shrinkingRadialCutoff_smooth (d:=d) (2*r)).comp
    (contDiff_id.sub contDiff_const)
  have χc : HasCompactSupport χ := (shrinkingRadialCutoff_support (d:=d) rp).1.comp_homeomorph H
  have χs' : tsupport χ ⊆ ball x₀ (2*r) := by
    have ts : tsupport χ = H ⁻¹' tsupport (shrinkingRadialCutoff (2*r)) := by
      rw [tsupport,tsupport,H.preimage_closure]
      rfl
    rw [ts]
    intro x hx
    have hh : x-x₀ ∈ ball (0:X) (2*r) := (shrinkingRadialCutoff_support rp).2 hx
    rwa [mem_ball,dist_zero_right,← dist_eq_norm] at hh
  have χ1 (x : X) (hx : x ∈ closedBall x₀ r) : χ x = 1 := by
    exact shrinkingRadialCutoff_one_on_half_closedBall rp
      (by simpa [mem_closedBall,dist_zero_right,dist_eq_norm,show 2*r/2 = r by ring] using hx)
  let z (x : X) := g x-g x₀
  let t (x : X) := χ x*z x
  let h (x : X) := t x+g x₀
  have zs : ContDiff ℝ ∞ z := gs.sub contDiff_const
  have ts : ContDiff ℝ ∞ t := χs.mul zs
  have hs : ContDiff ℝ ∞ h := ts.add contDiff_const
  have tc : HasCompactSupport t := χc.mul_right
  have tsub : tsupport t ⊆ tsupport χ := tsupport_mul_subset_left
  have e (x : X) : fderiv ℝ h x = fderiv ℝ t x := by
    exact (((ts.differentiable (by simp) x).hasFDerivAt).add_const _).fderiv
  refine ⟨h,hs,fun x hx => ?_,?_,?_⟩
  · change χ x*(g x-g x₀)+g x₀ = g x
    rw [χ1 x hx,one_mul,sub_add_cancel]
  · intro x
    rw [e x]
    by_cases hx : x ∈ tsupport χ
    · have R : dist x x₀ ≤ 2*r := (show dist x x₀ < 2*r from χs' hx).le
      have g0 : ‖z x‖ ≤ (L:ℝ)*(2*r) := by
        have q := (gl.dist_le_mul x x₀).trans (mul_le_mul_of_nonneg_left R L.coe_nonneg)
        simpa only [z,Real.dist_eq,Real.norm_eq_abs] using q
      have δ := (((χs.differentiable (by simp) x).hasFDerivAt).mul
        (((gs.differentiable (by simp) x).hasFDerivAt).sub_const (g x₀))).fderiv
      change fderiv ℝ t x = _ at δ
      rw [δ]
      have dc : ‖fderiv ℝ χ x‖ ≤ C/r := by
        have sd : DifferentiableAt ℝ (shrinkingRadialCutoff (d:=d) (2*r)) (x-x₀) :=
          (shrinkingRadialCutoff_smooth (d:=d) (2*r)).differentiable (by simp) (x-x₀)
        have hv : HasFDerivAt (fun y : X => y-x₀) (ContinuousLinearMap.id ℝ X) x :=
          (hasFDerivAt_id (𝕜:=ℝ) x).sub_const x₀
        have d : fderiv ℝ χ x = fderiv ℝ (shrinkingRadialCutoff (2*r)) (x-x₀) := by
          change fderiv ℝ (shrinkingRadialCutoff (d:=d) (2*r) ∘ (fun y : X => y-x₀)) x = _
          rw [(sd.hasFDerivAt.comp x hv).fderiv, ContinuousLinearMap.comp_id]
        rw [d]
        exact (ex (2*r) rp _).trans (div_le_div_of_nonneg_left C0 r0 (by linarith))
      have dg : ‖fderiv ℝ g x‖ ≤ (L:ℝ) := norm_fderiv_le_of_lipschitz ℝ gl
      have bχ : ‖χ x‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        exact shrinkingRadialCutoff_abs_le_one (r:=2*r) (x-x₀)
      calc
        _ ≤ ‖χ x‖*‖fderiv ℝ g x‖+‖z x‖*‖fderiv ℝ χ x‖ := by
          exact (norm_add_le _ _).trans_eq (by rw [norm_smul,norm_smul])
        _ ≤ 1*(L:ℝ)+((L:ℝ)*(2*r))*(C/r) := by
          exact add_le_add (mul_le_mul bχ dg (norm_nonneg _) zero_le_one)
            (mul_le_mul g0 dc (norm_nonneg _) (by positivity))
        _ = _ := by field_simp; ring
    · rw [fderiv_of_notMem_tsupport ℝ (fun ht => hx (tsub ht)),norm_zero]
      positivity
  · have td := ((contDiff_infty.mp ts) 2).fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)
    have hc := ContDiff.lipschitzWith_of_hasCompactSupport (tc.fderiv (𝕜:=ℝ)) td (by norm_num)
    simpa only [funext e] using hc

#print axioms uniform_slope_smooth_graph_extension
end
end WassersteinHarmonicMapUniqueness
