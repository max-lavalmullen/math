import MathProofs.WassersteinEuclideanDirichletGraph
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! A nearest exterior point of an open Euclidean source is a boundary
point. This identifies the first boundary center for a dyadic Harnack
chain without a smoothness or convexity assumption on the domain. -/
open Set Metric
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem euclidean_interior_nearest_boundary_depth {Ω : Set E}
    (oΩ : IsOpen Ω) (he : Ωᶜ.Nonempty) {x : E} (hx : x ∈ Ω) :
    ∃ y ∈ frontier Ω, 0 < infDist x Ωᶜ ∧ dist x y = infDist x Ωᶜ := by
  obtain ⟨y,hy,hDy⟩ := oΩ.isClosed_compl.exists_infDist_eq_dist he x
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  have dp : 0 < dist x y := dist_pos.mpr hxy
  have yc : y ∈ closure Ω := by
    by_contra hn
    obtain ⟨ε,hε,D⟩ := isOpen_iff.mp isClosed_closure.isOpen_compl y hn
    let t := min (1/2) (ε/(2*dist x y))
    have tp : 0 < t := lt_min (by norm_num) (by positivity)
    have t1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have little : t*dist x y < ε := by
      have b := (min_le_right (1/2) (ε/(2*dist x y))).trans (show ε/(2*dist x y) ≤ ε/(2*dist x y) from le_rfl)
      have M := (le_div_iff₀ (by positivity : 0 < 2*dist x y)).mp b
      linarith
    let z := y+t • (x-y)
    have zy : dist z y = t*dist x y := by
      rw [dist_eq_norm,show z-y = t • (x-y) by dsimp [z]; abel,norm_smul,
        Real.norm_of_nonneg tp.le,← dist_eq_norm]
    have zx : dist x z = (1-t)*dist x y := by
      rw [dist_eq_norm,show x-z = (1-t) • (x-y) by dsimp [z]; rw [sub_smul,one_smul]; abel,
        norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t1.le),← dist_eq_norm]
    have zo : z ∈ Ωᶜ := fun h ↦ (D (show dist z y < ε from zy.trans_lt little)) (subset_closure h)
    have H := infDist_le_dist_of_mem (x:=x) zo
    rw [hDy,zx] at H
    nlinarith [mul_pos tp dp]
  exact ⟨y,oΩ.frontier_eq.ge ⟨yc,hy⟩,hDy ▸ dp,hDy.symm⟩

#print axioms euclidean_interior_nearest_boundary_depth
end
end WassersteinHarmonicMapUniqueness
