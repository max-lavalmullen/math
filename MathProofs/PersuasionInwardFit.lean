import MathProofs.PersuasionFacetFit
import Mathlib.Algebra.Order.Ring.Pow

/-! Finite facet tolerances: strict inclusion, contraction inclusion and
the dimension-dependent linear bound for homothetic volume loss. -/

open scoped BigOperators
namespace JointPriorBiasPersuasion
open Set
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def affineScore (g : E →L[ℝ] ℝ) (b : ℝ) (x : E) := g x + b

def facetPolytope (D : Set E) (L : F → E →L[ℝ] ℝ) (b : F → ℝ) (δ : ℝ) :=
  {x ∈ D | ∀ j, δ ≤ affineScore (L j) (b j) x}

theorem facet_fit_strict_and_contract
    (D : Set E) (hD : Convex ℝ D) (L L' : F → E →L[ℝ] ℝ) (b b' : F → ℝ)
    (s : E) (hs : s ∈ D) {m ε δ t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hstrict : ε < δ) (hmargin : ∀ j, m ≤ affineScore (L j) (b j) s)
    (he : ∀ x ∈ D, ∀ j, |affineScore (L' j) (b' j) x-affineScore (L j) (b j) x| ≤ ε)
    (hcover : δ+ε ≤ t*m) :
    (∀ x ∈ facetPolytope D L' b' δ, ∀ j, 0 < affineScore (L j) (b j) x) ∧
    (∀ x ∈ facetPolytope D L b 0, (1-t) • x+t • s ∈ facetPolytope D L' b' δ) := by
  constructor
  · intro x hx j
    have he' := (abs_le.mp (he x hx.1 j)).2
    linarith [hx.2 j]
  · intro x hx
    have hD' := hD hx.1 hs (sub_nonneg.mpr ht₁) ht (by ring : 1-t+t = 1)
    refine ⟨hD',fun j ↦ ?_⟩
    have hf : affineScore (L j) (b j) ((1-t) • x+t • s) =
        (1-t)*affineScore (L j) (b j) x+t*affineScore (L j) (b j) s := by
      simp only [affineScore,map_add,map_smul,smul_eq_mul]
      ring
    have hm : t*m ≤ affineScore (L j) (b j) ((1-t) • x+t • s) := by
      rw [hf]
      exact (mul_le_mul_of_nonneg_left (hmargin j) ht).trans
        (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht₁) (hx.2 j)))
    linarith [(abs_le.mp (he _ hD' j)).1]

theorem affine_fit_error_bound (f g : E →L[ℝ] ℝ) (b c : ℝ) (x : E) :
    |affineScore f b x-affineScore g c x| ≤ ‖f-g‖*‖x‖+|b-c| := by
  rw [show affineScore f b x-affineScore g c x = (f-g) x + (b-c) by
    simp only [affineScore,ContinuousLinearMap.sub_apply]; ring]
  exact (abs_add_le _ _).trans (add_le_add_right (by
    rw [← Real.norm_eq_abs]
    exact (f-g).le_opNorm x) _)

theorem homothetic_relative_volume_loss (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 ≤ 1-(1-t)^d ∧ 1-(1-t)^d ≤ (d:ℝ)*t := by
  refine ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr ht₁) (by linarith)),?_⟩
  have h := one_add_mul_le_pow (a := -t) (by linarith : (-2:ℝ) ≤ -t) d
  rw [show 1 + -t = 1-t by ring] at h
  linarith

#print axioms facet_fit_strict_and_contract
#print axioms homothetic_relative_volume_loss

end
end JointPriorBiasPersuasion
