import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! Uniform volume in a small ball centered at any point of a full-dimensional
convex cell. This is the quantitative conversion used by the label certificate
in the fixed-instance learning proof. -/
namespace JointPriorBiasPersuasion
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem homothetic_ball_subset {C : Set E} (hC : Convex ℝ C)
    {z x : E} {ρ θ : ℝ} (hx : x ∈ C) (hz : ball z ρ ⊆ C) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ball ((1-θ) • x + θ • z) (θ*ρ) ⊆ C := by
  intro y hy
  let v := z + θ⁻¹ • (y - ((1-θ) • x + θ • z))
  have hve : dist v z = θ⁻¹ * dist y ((1-θ) • x + θ • z) := by
    rw [dist_eq_norm,dist_eq_norm]
    dsimp [v]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθ.le)]
  have hv : v ∈ ball z ρ := by
    change dist v z < ρ
    rw [hve,inv_mul_eq_div]
    exact (div_lt_iff₀ hθ).2 (by simpa only [mul_comm] using hy)
  have hy_eq : (1-θ) • x + θ • v = y := by
    dsimp [v]
    rw [smul_add,smul_smul,mul_inv_cancel₀ hθ.ne',one_smul]
    abel
  rw [← hy_eq]
  exact hC hx (hz hv) (sub_nonneg.mpr hθ1) hθ.le (by ring)

theorem convex_cell_uniform_inscribed_ball {C : Set E} (hC : Convex ℝ C)
    {z x : E} {ρ D r : ℝ} (hx : x ∈ C) (hz : ball z ρ ⊆ C) (hρ : 0 < ρ)
    (hD : dist z x ≤ D) (hr : 0 < r) (hrD : r ≤ D+ρ) :
    ∃ y, ball y ((ρ/(D+ρ))*r) ⊆ C ∩ ball x r := by
  let θ := r/(D+ρ)
  have hDρ : 0 < D+ρ := hr.trans_le hrD
  have hθ : 0 < θ := div_pos hr hDρ
  have hθ1 : θ ≤ 1 := (div_le_one hDρ).2 hrD
  let y := (1-θ) • x + θ • z
  have hradius : (ρ/(D+ρ))*r = θ*ρ := by unfold θ; ring
  have hcenter : dist y x = θ*dist z x := by
    rw [dist_eq_norm,dist_eq_norm]
    have H : y-x = θ • (z-x) := by dsimp [y]; module
    rw [H,norm_smul,Real.norm_of_nonneg hθ.le]
  have hsum : θ*ρ + θ*D = r := by
    unfold θ
    field_simp [hDρ.ne'] <;> ring
  rw [hradius]
  refine ⟨y, fun u hu => ⟨homothetic_ball_subset hC hx hz hθ hθ1 hu,?_⟩⟩
  change dist u x < r
  rw [← hsum]
  exact (dist_triangle u y x).trans_lt (add_lt_add_of_lt_of_le hu
    (hcenter.trans_le (mul_le_mul_of_nonneg_left hD hθ.le)))

section Volume
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem convex_cell_missing_volume_bound (μ : Measure E) [μ.IsAddHaarMeasure]
    {C Q : Set E} (hC : Convex ℝ C) {z x : E} {ρ D r : ℝ}
    (hx : x ∈ C) (hz : ball z ρ ⊆ C) (hρ : 0 < ρ)
    (hD : dist z x ≤ D) (hr : 0 < r) (hrD : r ≤ D+ρ)
    (hsep : r ≤ infDist x Q) :
    ENNReal.ofReal (((ρ/(D+ρ))*r) ^ Module.finrank ℝ E) * μ (ball 0 1) ≤ μ (C \ Q) := by
  obtain ⟨y,hy⟩ := convex_cell_uniform_inscribed_ball hC hx hz hρ hD hr hrD
  have H : ball y ((ρ/(D+ρ))*r) ⊆ C \ Q := by
    intro u hu
    have h := hy hu
    refine ⟨h.1,?_⟩
    intro hQ
    have hdist : dist u x < r := h.2
    rw [dist_comm] at hdist
    exact (not_lt_of_ge (hsep.trans (infDist_le_dist_of_mem hQ))) hdist
  have hr' : 0 < (ρ/(D+ρ))*r := mul_pos (div_pos hρ (hr.trans_le hrD)) hr
  rw [← μ.addHaar_ball_of_pos y hr']
  exact measure_mono H

/-- A certified inner set whose missing volume is below the explicit
dimension-power threshold is Hausdorff-close to the true convex cell. -/
theorem certified_cell_hausdorff_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {C Q : Set E} (hC : Convex ℝ C) (hQ : Q ⊆ C) {z : E} {ρ D r : ℝ}
    (hz : ball z ρ ⊆ C) (hρ : 0 < ρ) (hD : ∀ x ∈ C, dist z x ≤ D)
    (hr : 0 < r) (hrD : r ≤ D+ρ)
    (hcert : μ (C \ Q) <
      ENNReal.ofReal (((ρ/(D+ρ))*r) ^ Module.finrank ℝ E) * μ (ball 0 1)) :
    hausdorffDist C Q ≤ r := by
  apply hausdorffDist_le_of_infDist hr.le
  · intro x hx
    by_contra! H
    exact (not_lt_of_ge (convex_cell_missing_volume_bound μ hC hx hz hρ (hD x hx) hr hrD H.le)) hcert
  · intro x hx
    rw [infDist_zero_of_mem (hQ hx)]
    exact hr.le

end Volume

#print axioms convex_cell_uniform_inscribed_ball
#print axioms convex_cell_missing_volume_bound
#print axioms certified_cell_hausdorff_le
end
end JointPriorBiasPersuasion
