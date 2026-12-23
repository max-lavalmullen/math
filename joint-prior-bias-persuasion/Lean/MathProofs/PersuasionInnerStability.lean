import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-! Stability of inner approximations: a Hausdorff-close convex inner set
contains every point whose corresponding closed ball lies in the true cell. -/
namespace JointPriorBiasPersuasion
open Set Metric
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_eval_near_bound (f : E →L[ℝ] ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hcn : c < ‖f‖) :
    ∃ v : E, ‖v‖ = 1 ∧ c < f v := by
  by_contra! h
  apply hcn.not_ge
  apply f.opNorm_le_bound hc
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let v := ‖x‖⁻¹ • x
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
  have hp := h v hv
  have hm := h (-v) (by simpa using hv)
  have he : f v = f x/‖x‖ := by simp [v,div_eq_mul_inv,mul_comm]
  rw [map_neg,he] at hm
  rw [he] at hp
  have hab : |f x/‖x‖| ≤ c := abs_le.mpr ⟨by linarith, hp⟩
  rw [abs_div, abs_of_nonneg (norm_nonneg x)] at hab
  exact (div_le_iff₀ hxn).1 hab

theorem convex_inner_closed_ball_stability {Q C : Set E} {x : E} {r : ℝ}
    (hr : 0 < r) (hQ : Convex ℝ Q) (hcQ : IsClosed Q) (hne : Q.Nonempty)
    (hball : closedBall x r ⊆ C) (hclose : ∀ y ∈ C, infDist y Q ≤ r) :
    x ∈ Q := by
  by_contra h
  obtain ⟨f,u,hsep,hxu⟩ := geometric_hahn_banach_closed_point hQ hcQ h
  let δ := f x-u
  have hδ : 0 < δ := sub_pos.mpr hxu
  have hf : f ≠ 0 := by
    rintro rfl
    obtain ⟨q,hq⟩ := hne
    have H := hsep q hq
    simp at H hxu
    linarith
  have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let η := min (δ/(4*r)) (‖f‖/2)
  have hη : 0 < η := lt_min (div_pos hδ (by positivity)) (by positivity)
  have hηn : η ≤ ‖f‖/2 := min_le_right .. 
  have hηδ : r*η ≤ δ/4 := by
    have H := (le_div_iff₀ (by positivity : 0<4*r)).1 (min_le_left (δ/(4*r)) (‖f‖/2))
    nlinarith
  obtain ⟨v,hv,hfv⟩ := exists_eval_near_bound f (by linarith : 0 ≤ ‖f‖-η)
    (by linarith : ‖f‖-η < ‖f‖)
  let y := x+r • v
  have hy : y ∈ C := by
    apply hball
    rw [mem_closedBall,dist_eq_norm,show y-x = r • v by dsimp [y]; abel,
      norm_smul,Real.norm_of_nonneg hr.le,hv,mul_one]
  have hdist : infDist y Q < r+δ/(4*‖f‖) :=
    (hclose y hy).trans_lt (by linarith [div_pos hδ (by positivity : 0<4*‖f‖)])
  obtain ⟨q,hq,hdq⟩ := (infDist_lt_iff hne).1 hdist
  have hlower : ‖f‖*r + δ/2 < f y-f q := by
    have H := mul_lt_mul_of_pos_left hfv hr
    have HS := hsep q hq
    have he : f y = f x+r*f v := by simp [y]
    rw [he]
    dsimp [δ] at hηδ ⊢
    nlinarith
  have hupper : f y-f q < ‖f‖*r + δ/2 := by
    have Ha : f y-f q ≤ ‖f‖ * dist y q := by
      calc
        _ ≤ ‖f (y-q)‖ := by rw [map_sub,Real.norm_eq_abs]; exact le_abs_self _
        _ ≤ _ := by rw [dist_eq_norm]; exact f.le_opNorm _
    have H := mul_lt_mul_of_pos_left hdq hfn
    have he : ‖f‖*(r+δ/(4*‖f‖)) = ‖f‖*r+δ/4 := by
      field_simp [hfn.ne'] <;> ring
    rw [he] at H
    linarith
  exact (not_lt_of_ge hupper.le) hlower

#print axioms convex_inner_closed_ball_stability
end
end JointPriorBiasPersuasion
