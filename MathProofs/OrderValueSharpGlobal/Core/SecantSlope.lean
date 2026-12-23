import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OrderValue
noncomputable section

/-- A maximum of two functions has a finite-step slope between the
slopes of its inputs, even when the maximizing branch changes. -/
theorem secant_max_nonneg {h x y X Y d D : ℝ}
    (hh : 0 ≤ h) (p : y-x=h*d) (q : Y-X=h*D) :
    ∃ v, min d D≤v ∧ v≤max d D ∧ max y Y-max x X=h*v := by
  by_cases hz : h=0
  · subst h
    have e : y=x := by linarith
    have E : Y=X := by linarith
    refine ⟨d,min_le_left _ _,le_max_left _ _,?_⟩
    rw [e,E]; ring
  have hp : 0<h := lt_of_le_of_ne hh (Ne.symm hz)
  have Ld := mul_le_mul_of_nonneg_left (min_le_left d D) hh
  have LD := mul_le_mul_of_nonneg_left (min_le_right d D) hh
  have Ud := mul_le_mul_of_nonneg_left (le_max_left d D) hh
  have UD := mul_le_mul_of_nonneg_left (le_max_right d D) hh
  have L : max x X+h*min d D≤max y Y := by
    rcases le_total x X with a|a
    · rw [max_eq_right a]; linarith only [LD,q,le_max_right y Y]
    · rw [max_eq_left a]; linarith only [Ld,p,le_max_left y Y]
  have U : max y Y≤max x X+h*max d D := by
    apply max_le
    · linarith only [Ud,p,le_max_left x X]
    · linarith only [UD,q,le_max_right x X]
  let v := (max y Y-max x X)/h
  refine ⟨v,?_,?_,?_⟩
  · apply (le_div_iff₀ hp).mpr
    linarith only [L,show min d D*h=h*min d D by ring]
  · apply (div_le_iff₀ hp).mpr
    linarith only [U,show max d D*h=h*max d D by ring]
  · dsimp [v]
    rw [mul_comm h,div_mul_cancel₀ _ hz]

theorem secant_max {h x y X Y d D : ℝ}
    (p : y-x=h*d) (q : Y-X=h*D) :
    ∃ v, min d D≤v ∧ v≤max d D ∧ max y Y-max x X=h*v := by
  by_cases hh : 0≤h
  · exact secant_max_nonneg hh p q
  · have H : 0≤-h := neg_nonneg.mpr (le_of_not_ge hh)
    have p' : x-y=(-h)*d := by linarith only [p,show (-h)*d=-(h*d) by ring]
    have q' : X-Y=(-h)*D := by linarith only [q,show (-h)*D=-(h*D) by ring]
    obtain ⟨v,L,U,E⟩ := secant_max_nonneg H p' q'
    exact ⟨v,L,U,by linarith only [E,show (-h)*v=-(h*v) by ring]⟩

theorem secant_min {h x y X Y d D : ℝ}
    (p : y-x=h*d) (q : Y-X=h*D) :
    ∃ v, min d D≤v ∧ v≤max d D ∧ min y Y-min x X=h*v := by
  have p' : (-y)-(-x)=h*(-d) := by linarith only [p,show h*(-d)=-(h*d) by ring]
  have q' : (-Y)-(-X)=h*(-D) := by linarith only [q,show h*(-D)=-(h*D) by ring]
  obtain ⟨v,L,U,E⟩ := secant_max p' q'
  rw [max_neg_neg,max_neg_neg] at E
  refine ⟨-v,?_,?_,?_⟩
  · rw [max_neg_neg] at U
    linarith only [U]
  · rw [min_neg_neg] at L
    linarith only [L]
  · linarith only [E,show h*(-v)=-(h*v) by ring]

#print axioms secant_max
#print axioms secant_min
end
end OrderValue
