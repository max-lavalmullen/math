import MathProofs.CorrelationGapBlockMixtureContraction
namespace MathProofs.DiametralMixtures
open Finset
noncomputable section
variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

/-- For a vertex family with a single diametral rectangle, exactly the
positive and negative coefficient-difference supports determine equality
in the sharp contraction bound. The diagonal is included automatically. -/
theorem contraction_equality_rectangle (P : ι → α → ℝ)
    (a b : ι → ℝ) (asum : ∑ i,a i=1) (bsum : ∑ i,b i=1)
    (D : ℝ) (A B : Finset ι)
    (rect : ∀ u v : ι → ℝ, (∀ i,0 ≤ u i) → (∀ i,0 ≤ v i) →
      (∑ i,u i=1) → (∑ i,v i=1) →
      (tv (mix P u) (mix P v)=D ↔
        ((∀ i,0 < u i → i∈A) ∧ (∀ i,0 < v i → i∈B)) ∨
        ((∀ i,0 < u i → i∈B) ∧ (∀ i,0 < v i → i∈A)))) :
    tv (mix P a) (mix P b)=D*tv a b ↔
      ((∀ i,b i < a i → i∈A) ∧ (∀ i,a i < b i → i∈B)) ∨
      ((∀ i,b i < a i → i∈B) ∧ (∀ i,a i < b i → i∈A)) := by
  by_cases T : 0 < tv a b
  · obtain ⟨un,vn,us,vs,E⟩:=mixture_tv_normalized P a b asum bsum T
    let u : ι → ℝ := fun i=>posDiff a b i/tv a b
    let v : ι → ℝ := fun i=>posDiff b a i/tv a b
    have X(i : ι) : 0 < u i ↔ b i < a i := by
      change 0 < max (a i-b i) 0 / tv a b ↔ _
      rw [div_pos_iff_of_pos_right T]
      constructor
      · intro H
        by_contra N
        rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt N))] at H
        exact (lt_irrefl 0) H
      · intro H
        exact lt_of_lt_of_le (sub_pos.mpr H) (le_max_left _ _)
    have Y(i : ι) : 0 < v i ↔ a i < b i := by
      change 0 < max (b i-a i) 0 / tv a b ↔ _
      rw [div_pos_iff_of_pos_right T]
      constructor
      · intro H
        by_contra N
        rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt N))] at H
        exact (lt_irrefl 0) H
      · intro H
        exact lt_of_lt_of_le (sub_pos.mpr H) (le_max_left _ _)
    have H := rect u v un vn us vs
    have E' : tv (mix P a) (mix P b)=tv a b*tv (mix P u) (mix P v) := E
    rw [E',mul_comm D]
    have I : tv a b * tv (mix P u) (mix P v)=tv a b*D ↔ tv (mix P u) (mix P v)=D := by
      exact mul_right_inj' T.ne'
    rw [I,H]
    simp_rw [X,Y]
  · have Z : tv a b=0 := le_antisymm (le_of_not_gt T) (tv_nonneg a b)
    have H:=tv_zero_eq a b Z
    subst b
    simp [tv]

#print axioms contraction_equality_rectangle
end
end MathProofs.DiametralMixtures
