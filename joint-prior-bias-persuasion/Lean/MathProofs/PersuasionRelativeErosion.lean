import MathProofs.PersuasionColumnStability

/-! Lift the separation theorem to the affine likelihood simplex and then to
all columns of a positive-reference perturbation of a direct matrix. -/

open scoped BigOperators
namespace JointPriorBiasPersuasion
open Set Metric
noncomputable section
variable {I A : Type*} [Fintype I] [Fintype A]

def sumCoordinates : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun := columnTotal
  map_add' x y := by simp [columnTotal, Finset.sum_add_distrib]
  map_smul' c x := by simp [columnTotal, ← Finset.mul_sum]

theorem relative_ball_stability_of_convex_inner {Q C : Set (I → ℝ)} {x : I → ℝ} {r : ℝ}
    (hr : 0 < r) (hQ : Convex ℝ Q) (hQc : IsClosed Q) (hn : Q.Nonempty)
    (hx : columnTotal x = 1) (hQt : ∀ q ∈ Q, columnTotal q = 1)
    (hb : ∀ v, columnTotal v = 1 → ‖v-x‖ ≤ r → v ∈ C)
    (hclose : ∀ v ∈ C, ∃ q ∈ Q, ‖v-q‖ ≤ r) : x ∈ Q := by
  let H := LinearMap.ker (sumCoordinates (I:=I))
  let f (v : H) : I → ℝ := x + (v : I → ℝ)
  have hf : Continuous f := continuous_const.add continuous_subtype_val
  have hH (v : H) : columnTotal (v : I → ℝ) = 0 := v.property
  have ht (v : H) : columnTotal (f v) = 1 := by
    change columnTotal (x+(v : I → ℝ)) = 1
    rw [show columnTotal (x+(v : I → ℝ)) = columnTotal x + columnTotal (v : I → ℝ) from
      (sumCoordinates (I:=I)).map_add _ _,hx,hH,add_zero]
  have f_surj (q : I → ℝ) (hqt : columnTotal q = 1) : ∃ v : H, f v = q := by
    have he : q-x ∈ H := by
      change sumCoordinates (q-x) = 0
      rw [map_sub]
      change columnTotal q-columnTotal x = 0
      rw [hqt,hx,sub_self]
    exact ⟨⟨q-x,he⟩,by dsimp [f]; abel⟩
  let C' := f ⁻¹' C
  let Q' := f ⁻¹' Q
  have hQ' : Convex ℝ Q' := by
    intro p hp q hq a b ha hb hab
    change f (a • p + b • q) ∈ Q
    have he : f (a • p + b • q) = a • f p + b • f q := by
      funext i
      change x i+(a*(p : I → ℝ) i+b*(q : I → ℝ) i) =
        a*(x i+(p : I → ℝ) i)+b*(x i+(q : I → ℝ) i)
      linear_combination -(x i) * hab
    rw [he]
    exact hQ hp hq ha hb hab
  have hQn : Q'.Nonempty := by
    obtain ⟨q,hq⟩ := hn
    obtain ⟨v,hv⟩ := f_surj q (hQt q hq)
    exact ⟨v,by change f v ∈ Q; rwa [hv]⟩
  have hball : closedBall (0:H) r ⊆ C' := by
    intro v hv
    change f v ∈ C
    refine hb (f v) (ht v) ?_
    rw [mem_closedBall, dist_zero_right] at hv
    rw [show f v-x = (v : I → ℝ) by dsimp [f]; abel]
    exact hv
  have hdist (v : H) (hv : v ∈ C') : infDist v Q' ≤ r := by
    obtain ⟨q,hq,hvq⟩ := hclose (f v) hv
    obtain ⟨w,hw⟩ := f_surj q (hQt q hq)
    have wmem : w ∈ Q' := by change f w ∈ Q; rwa [hw]
    apply (infDist_le_dist_of_mem wmem).trans
    rw [dist_eq_norm]
    change ‖(v : I → ℝ)-(w : I → ℝ)‖ ≤ r
    rw [← hw,show f v-f w = (v : I → ℝ)-(w : I → ℝ) by dsimp [f]; abel] at hvq
    exact hvq
  have hzero := convex_inner_closed_ball_stability hr hQ' (hQc.preimage hf) hQn hball hdist
  change f 0 ∈ Q at hzero
  simpa [f] using hzero

theorem direct_mix_column_in_learned_cell [Nonempty I] (μ : I → ℝ) (α e : ℝ)
    (u : A → I → ℝ) (a : A) (x y : A → I → ℝ) (hxr : DirectRows x) (hyr : DirectRows y)
    (hxw : weaklyWins μ α u a (x a)) (hyw : weaklyWins μ α u a (y a))
    (hyn : ∀ i, 0 < y a i) (he : 0 < e) (he' : e ≤ 1)
    {Q : Set (I → ℝ)} (hQ : Convex ℝ Q) (hQc : IsClosed Q) (hQn : Q.Nonempty)
    (hQt : Q ⊆ likelihoodSimplex I) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hball : ∀ v, columnTotal v = 1 → ‖v-normalizedColumn (y a)‖ ≤ r →
      v ∈ weakCell μ α u a)
    (hclose : ∀ v ∈ weakCell μ α u a, ∃ q ∈ Q, ‖v-q‖ ≤ ε)
    (hbudget : ε ≤ e * columnTotal (y a) / (Fintype.card I : ℝ) * r) :
    normalizedColumn ((1-e) • x a + e • y a) ∈ Q := by
  let z := (1-e) • x a + e • y a
  let q := normalizedColumn (y a)
  obtain ⟨p,hp,w,hw₀,hw₁,heq⟩ := normalized_mix_weight μ α e u a x y
     hxr hyr hxw hyw hyn he he'
  change normalizedColumn z = (1-w) • p + w • q at heq
  have hy0 := columnTotal_pos hyn
  have hcard : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hw : 0 < w := (div_pos (mul_pos he hy0) hcard).trans_le hw₀
  have hp' : columnTotal p = 1 := hp.1.2
  have hq' : columnTotal q = 1 := (normalizedColumn_mem (fun i ↦ (hyn i).le) hy0).2
  have hz' : columnTotal (normalizedColumn z) = 1 := by
    rw [heq,columnTotal_affine,hp',hq']
    ring
  refine relative_ball_stability_of_convex_inner hε hQ hQc hQn hz'
    (fun q hq ↦ (hQt hq).2) ?_ hclose
  intro v hvt hvn
  apply affine_normalized_mix_contains_ball (weak_cell_convex (μ:=μ) (α:=α) (u:=u) (a:=a))
    hp hp' hq' hw hw₁ hball v hvt
  rw [← heq]
  exact hvn.trans (hbudget.trans (mul_le_mul_of_nonneg_right hw₀ hr.le))

#print axioms relative_ball_stability_of_convex_inner
#print axioms direct_mix_column_in_learned_cell

end
end JointPriorBiasPersuasion
