import MathProofs.DecisionStoppingTimingWeighted
namespace DecisionStoppingTiming.General
open Finset
noncomputable section
variable {X Y:Type*} [Fintype X] [Fintype Y]

def weightedPay (a₀ a₁:X→ℝ) (j₀ j₁:X→Y→ℝ) (d₀ d₁ c:ℝ) (π:Plan X Y):ℝ :=
  ∑ x,(π.stop0 x*(d₀*a₀ x)+π.stop1 x*(d₁*a₁ x)+
    π.wait x*((∑ y,((1-π.terminal1 x y)*(d₀*j₀ x y)+π.terminal1 x y*(d₁*j₁ x y)))-c*cellMass a₀ a₁ x))

/-- The cost-specific ceiling survives all opposite binary-action
statewise stakes in [0,1], not just symmetric classification rewards.
Subtracting state-dependent baseline utilities does not change the gap.
The cost is paid by the original probability mass, not payoff mass. -/
theorem weighted_cost_upper (a₀ a₁:X→ℝ) (b₀ b₁:Y→ℝ)
    (A₀:∀ x,0 ≤ a₀ x) (A₁:∀ x,0 ≤ a₁ x)
    (B₀:∀ y,0 ≤ b₀ y) (B₁:∀ y,0 ≤ b₁ y)
    (E₀:mass a₀=mass b₀) (E₁:mass a₁=mass b₁) (T:mass a₀+mass a₁=1)
    (d₀ d₁ c:ℝ) (D₀:0 ≤ d₀ ∧ d₀ ≤ 1) (D₁:0 ≤ d₁ ∧ d₁ ≤ 1) (C:0 ≤ c):
    ∃ j₀ j₁:X→Y→ℝ,Joint a₀ b₀ j₀ ∧ Joint a₁ b₁ j₁ ∧
      ∀ π:Plan X Y,weightedPay a₀ a₁ j₀ j₁ d₀ d₁ c π ≤
        max (bayes (scale d₀ a₀) (scale d₁ a₁)) (bayes (scale d₀ b₀) (scale d₁ b₁)-c)+max 0 (c*(1-2*c)) := by
  obtain ⟨j₀,j₁,J₀,J₁,E⟩:=weighted_least_favorable_joint a₀ a₁ b₀ b₁ A₀ A₁ B₀ B₁ E₀ E₁ d₀ d₁ D₀.1 D₁.1
  let a:=scale d₀ a₀
  let b:=scale d₁ a₁
  let k:=scaleJoint d₀ j₀
  let l:=scaleJoint d₁ j₁
  have JS (d:ℝ) (D:0 ≤ d) (a:X→ℝ) (b:Y→ℝ) (j:X→Y→ℝ) (H:Joint a b j):
      Joint (scale d a) (scale d b) (scaleJoint d j):=by
    refine ⟨fun x y=>mul_nonneg D (H.1 x y),?_,?_⟩
    · intro x;unfold scaleJoint scale; rw [←mul_sum,H.2.1]
    · intro y;unfold scaleJoint scale; rw [←mul_sum,H.2.2]
  have K₀:=JS d₀ D₀.1 a₀ b₀ j₀ J₀
  have K₁:=JS d₁ D₁.1 a₁ b₁ j₁ J₁
  let m:=cellMass a₀ a₁
  let g:=fun x=>(cellBest k l x-cellBase a b x)/m x
  have M:∀ x,0 ≤ m x:=fun x=>add_nonneg (A₀ x) (A₁ x)
  have MT:∑ x,m x=1:=by unfold m cellMass;rw [sum_add_distrib];exact T
  have GS(x:X):(0 ≤ g x ∧ g x ≤ 1/2) ∧ m x*g x=cellBest k l x-cellBase a b x:=by
    obtain ⟨N,F,G,H⟩:=best_bounds a b _ _ k l K₀ K₁ x
    have Q:cellMass a b x ≤ m x:=by
      change d₀*a₀ x+d₁*a₁ x ≤ a₀ x+a₁ x
      have L:=mul_le_mul_of_nonneg_right D₀.2 (A₀ x)
      have R:=mul_le_mul_of_nonneg_right D₁.2 (A₁ x)
      linarith only [L,R]
    have U:cellBest k l x-cellBase a b x ≤ m x/2:=by linarith only [G,H,Q]
    by_cases Z:m x=0
    · have A:cellBest k l x-cellBase a b x=0:=by linarith only [F,U,Z]
      simp [g,Z,A]
    · have P:0 < m x:=lt_of_le_of_ne (M x) (Ne.symm Z)
      refine ⟨⟨div_nonneg (sub_nonneg.mpr F) P.le,(div_le_iff₀ P).mpr (by linarith only [U])⟩,?_⟩
      unfold g
      field_simp
  have G:∀ x,0 ≤ g x ∧ g x ≤ 1/2:=fun x=>(GS x).1
  have V:∑ x,m x*g x=jointBayes k l-bayes a b:=by
    simp_rw [fun x=>(GS x).2,sum_sub_distrib];rfl
  change jointBayes k l=max (bayes a b) (bayes (scale d₀ b₀) (scale d₁ b₁)) at E
  rw [E] at V
  have D:=DecisionStoppingTiming.selective_waiting_cost_bound m g M MT G c C
  rw [V] at D
  have Eq:bayes a b+max 0 (max (bayes a b) (bayes (scale d₀ b₀) (scale d₁ b₁))-bayes a b-c)=
      max (bayes a b) (bayes (scale d₀ b₀) (scale d₁ b₁)-c):=by
    let A:=bayes a b
    let B:=bayes (scale d₀ b₀) (scale d₁ b₁)
    change A+max 0 (max A B-A-c)=max A (B-c)
    rcases le_total A B with H|H
    · rw [max_eq_right H]
      rcases le_total A (B-c) with K|K
      · rw [max_eq_right (by linarith only [K]),max_eq_right K];ring
      · rw [max_eq_left (by linarith only [K]),max_eq_left K];ring
    · rw [max_eq_left H,max_eq_left (by linarith only [H,C]),max_eq_left (by linarith only [H,C])];ring
  refine ⟨j₀,j₁,J₀,J₁,fun π=>?_⟩
  have UB:weightedPay a₀ a₁ j₀ j₁ d₀ d₁ c π ≤ bayes a b+∑ x,m x*max 0 (g x-c):=by
    unfold weightedPay bayes
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro x _
    let B:=cellBase a b x
    let U:=B+m x*max 0 (g x-c)
    have LB:B ≤ U:=le_add_of_nonneg_right (mul_nonneg (M x) (le_max_left _ _))
    have R:cellBest k l x-c*m x ≤ U:=by
      have H:=mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (g x-c)) (M x)
      have G':=(GS x).2
      dsimp [U]
      nlinarith only [H,G']
    have W:(∑ y,((1-π.terminal1 x y)*k x y+π.terminal1 x y*l x y)) ≤ cellBest k l x:=by
      unfold cellBest
      apply sum_le_sum
      intro y _
      have H:0 ≤ 1-π.terminal1 x y:=by linarith [(π.terminalBounds x y).2]
      have A:=mul_le_mul_of_nonneg_left (le_max_left (k x y) (l x y)) H
      have D:=mul_le_mul_of_nonneg_left (le_max_right (k x y) (l x y)) (π.terminalBounds x y).1
      nlinarith only [A,D]
    have G₀:=mul_le_mul_of_nonneg_left ((le_max_left (a x) (b x)).trans LB) (π.nonneg0 x)
    have G₁:=mul_le_mul_of_nonneg_left ((le_max_right (a x) (b x)).trans LB) (π.nonneg1 x)
    have GW:=mul_le_mul_of_nonneg_left ((sub_le_sub_right W (c*m x)).trans R) (π.nonnegW x)
    have Q:(π.stop0 x*U+π.stop1 x*U+π.wait x*U)=U:=by rw [←add_mul,←add_mul,π.total,one_mul]
    change π.stop0 x*a x+π.stop1 x*b x+π.wait x*((∑ y,((1-π.terminal1 x y)*k x y+π.terminal1 x y*l x y))-c*m x) ≤ U
    linarith only [G₀,G₁,GW,Q]
  change weightedPay _ _ _ _ _ _ _ π ≤ max (bayes a b) (bayes (scale d₀ b₀) (scale d₁ b₁)-c)+_
  linarith only [UB,D,Eq]

#print axioms weighted_cost_upper
end
end DecisionStoppingTiming.General
