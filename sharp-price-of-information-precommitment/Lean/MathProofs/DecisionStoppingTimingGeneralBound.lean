import MathProofs.DecisionStoppingTimingGeneralCoupling
import MathProofs.DecisionStoppingTimingJensen
namespace DecisionStoppingTiming.General
open Finset
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A possibly randomized stopping plan, with a choice of action at the
first signal, continuation, and conditional terminal action. Probability
of each first-stage option is chosen from X; terminal action may depend
on both signals. Randomization is independent of the unknown coupling. -/
structure Plan (X Y:Type*) where
  stop0 : X→ℝ
  stop1 : X→ℝ
  wait : X→ℝ
  terminal1 : X→Y→ℝ
  nonneg0 : ∀ x,0 ≤ stop0 x
  nonneg1 : ∀ x,0 ≤ stop1 x
  nonnegW : ∀ x,0 ≤ wait x
  total : ∀ x,stop0 x+stop1 x+wait x=1
  terminalBounds : ∀ x y,0 ≤ terminal1 x y ∧ terminal1 x y ≤ 1

def cellMass (a₀ a₁:X→ℝ) (x:X) := a₀ x+a₁ x
def cellBest (j₀ j₁:X→Y→ℝ) (x:X) := ∑ y,max (j₀ x y) (j₁ x y)
def cellBase (a₀ a₁:X→ℝ) (x:X) := max (a₀ x) (a₁ x)
def benefit (a₀ a₁:X→ℝ) (j₀ j₁:X→Y→ℝ) (x:X) :=
  (cellBest j₀ j₁ x-cellBase a₀ a₁ x)/cellMass a₀ a₁ x

def payoff (a₀ a₁:X→ℝ) (j₀ j₁:X→Y→ℝ) (c:ℝ) (π:Plan X Y):ℝ :=
  ∑ x,(π.stop0 x*a₀ x+π.stop1 x*a₁ x+
    π.wait x*((∑ y,((1-π.terminal1 x y)*j₀ x y+π.terminal1 x y*j₁ x y))-c*cellMass a₀ a₁ x))

theorem best_bounds (a₀ a₁:X→ℝ) (b₀ b₁:Y→ℝ) (j₀ j₁:X→Y→ℝ)
    (J₀:Joint a₀ b₀ j₀) (J₁:Joint a₁ b₁ j₁) (x:X):
    0 ≤ cellMass a₀ a₁ x ∧ cellBase a₀ a₁ x ≤ cellBest j₀ j₁ x ∧
      cellBest j₀ j₁ x ≤ cellMass a₀ a₁ x ∧ cellMass a₀ a₁ x/2 ≤ cellBase a₀ a₁ x := by
  have A:0 ≤ a₀ x:=by rw [←J₀.2.1 x];exact sum_nonneg fun y _=>J₀.1 x y
  have B:0 ≤ a₁ x:=by rw [←J₁.2.1 x];exact sum_nonneg fun y _=>J₁.1 x y
  unfold cellMass cellBase cellBest
  refine ⟨add_nonneg A B,?_,?_,?_⟩
  · apply max_le
    · rw [←J₀.2.1 x];exact sum_le_sum fun y _=>le_max_left _ _
    · rw [←J₁.2.1 x];exact sum_le_sum fun y _=>le_max_right _ _
  · rw [←J₀.2.1 x,←J₁.2.1 x,←sum_add_distrib]
    apply sum_le_sum
    intro y _
    exact max_le (le_add_of_nonneg_right (J₁.1 x y)) (le_add_of_nonneg_left (J₀.1 x y))
  · have L:=le_max_left (a₀ x) (a₁ x)
    have R:=le_max_right (a₀ x) (a₁ x)
    linarith only [L,R]

theorem benefit_spec (a₀ a₁:X→ℝ) (b₀ b₁:Y→ℝ) (j₀ j₁:X→Y→ℝ)
    (J₀:Joint a₀ b₀ j₀) (J₁:Joint a₁ b₁ j₁) (x:X):
    (0 ≤ benefit a₀ a₁ j₀ j₁ x ∧ benefit a₀ a₁ j₀ j₁ x ≤ 1/2) ∧
    cellMass a₀ a₁ x*benefit a₀ a₁ j₀ j₁ x=cellBest j₀ j₁ x-cellBase a₀ a₁ x := by
  obtain ⟨N,A,B,C⟩:=best_bounds a₀ a₁ b₀ b₁ j₀ j₁ J₀ J₁ x
  by_cases Z:cellMass a₀ a₁ x=0
  · have E:cellBest j₀ j₁ x-cellBase a₀ a₁ x=0:=by linarith only [A,B,C,Z]
    simp [benefit,Z,E]
  · have P:0 < cellMass a₀ a₁ x:=lt_of_le_of_ne N (Ne.symm Z)
    refine ⟨⟨div_nonneg (sub_nonneg.mpr A) N,(div_le_iff₀ P).mpr (by linarith only [B,C])⟩,?_⟩
    unfold benefit
    field_simp

/-- Against every fixed coupling, no feasible mixed history policy can
outperform the corresponding Bayesian selective-waiting value. -/
theorem payoff_upper (a₀ a₁:X→ℝ) (b₀ b₁:Y→ℝ) (j₀ j₁:X→Y→ℝ)
    (J₀:Joint a₀ b₀ j₀) (J₁:Joint a₁ b₁ j₁) (π:Plan X Y) (c:ℝ):
    payoff a₀ a₁ j₀ j₁ c π ≤
      bayes a₀ a₁+∑ x,cellMass a₀ a₁ x*max 0 (benefit a₀ a₁ j₀ j₁ x-c) := by
  unfold payoff bayes
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro x _
  let m:=cellMass a₀ a₁ x
  let B:=cellBase a₀ a₁ x
  let K:=B+m*max 0 (benefit a₀ a₁ j₀ j₁ x-c)
  have N:= (best_bounds a₀ a₁ b₀ b₁ j₀ j₁ J₀ J₁ x).1
  have E: m*benefit a₀ a₁ j₀ j₁ x=cellBest j₀ j₁ x-B:=
    (benefit_spec a₀ a₁ b₀ b₁ j₀ j₁ J₀ J₁ x).2
  have L:B ≤ K:=le_add_of_nonneg_right (mul_nonneg N (le_max_left _ _))
  have R:cellBest j₀ j₁ x-c*m ≤ K:=by
    have H:=mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (benefit a₀ a₁ j₀ j₁ x-c)) N
    dsimp [K]
    nlinarith only [H,E]
  have W:(∑ y,((1-π.terminal1 x y)*j₀ x y+π.terminal1 x y*j₁ x y)) ≤ cellBest j₀ j₁ x:=by
    unfold cellBest
    apply sum_le_sum
    intro y _
    have H:0 ≤ 1-π.terminal1 x y:=by linarith [(π.terminalBounds x y).2]
    have A:=mul_le_mul_of_nonneg_left (le_max_left (j₀ x y) (j₁ x y)) H
    have D:=mul_le_mul_of_nonneg_left (le_max_right (j₀ x y) (j₁ x y)) (π.terminalBounds x y).1
    nlinarith only [A,D]
  have G₀:=mul_le_mul_of_nonneg_left ((le_max_left (a₀ x) (a₁ x)).trans L) (π.nonneg0 x)
  have G₁:=mul_le_mul_of_nonneg_left ((le_max_right (a₀ x) (a₁ x)).trans L) (π.nonneg1 x)
  have GW:=mul_le_mul_of_nonneg_left ((sub_le_sub_right W (c*m)).trans R) (π.nonnegW x)
  have Q:(π.stop0 x*K+π.stop1 x*K+π.wait x*K)=K:=by
    rw [←add_mul,←add_mul,π.total,one_mul]
  change _ ≤ K
  linarith only [G₀,G₁,GW,Q]

/-- Global sharp upper bound for the gain of adaptive information
acquisition over committing ex ante to either source, valid for
arbitrary finite signal alphabets and binary correct classification.
One fixed least-favorable coupling works simultaneously against every
admissible randomized plan. -/
theorem universal_eighth_upper (a₀ a₁:X→ℝ) (b₀ b₁:Y→ℝ)
    (A₀:∀ x,0 ≤ a₀ x) (A₁:∀ x,0 ≤ a₁ x)
    (B₀:∀ y,0 ≤ b₀ y) (B₁:∀ y,0 ≤ b₁ y)
    (E₀:mass a₀=mass b₀) (E₁:mass a₁=mass b₁)
    (T:mass a₀+mass a₁=1) (c:ℝ) (C:0 ≤ c):
    ∃ j₀ j₁:X→Y→ℝ,Joint a₀ b₀ j₀ ∧ Joint a₁ b₁ j₁ ∧
      ∀ π:Plan X Y,payoff a₀ a₁ j₀ j₁ c π ≤ max (bayes a₀ a₁) (bayes b₀ b₁-c)+1/8 := by
  obtain ⟨j₀,j₁,J₀,J₁,E⟩:=least_favorable_joint a₀ a₁ b₀ b₁ A₀ A₁ B₀ B₁ E₀ E₁
  let m:=cellMass a₀ a₁
  let g:=benefit a₀ a₁ j₀ j₁
  have M:∀ x,0 ≤ m x:=fun x=>(best_bounds a₀ a₁ b₀ b₁ j₀ j₁ J₀ J₁ x).1
  have G:∀ x,0 ≤ g x ∧ g x ≤ 1/2:=fun x=>(benefit_spec a₀ a₁ b₀ b₁ j₀ j₁ J₀ J₁ x).1
  have MT:∑ x,m x=1:=by
    unfold m cellMass
    rw [sum_add_distrib]
    exact T
  have V:∑ x,m x*g x=jointBayes j₀ j₁-bayes a₀ a₁:=by
    simp_rw [m,g,fun x=>(benefit_spec a₀ a₁ b₀ b₁ j₀ j₁ J₀ J₁ x).2,sum_sub_distrib]
    rfl
  rw [E] at V
  have D:=DecisionStoppingTiming.selective_waiting_bound m g M MT G c C
  rw [V] at D
  have Eq:bayes a₀ a₁+max 0 (max (bayes a₀ a₁) (bayes b₀ b₁)-bayes a₀ a₁-c)=
      max (bayes a₀ a₁) (bayes b₀ b₁-c):=by
    rcases le_total (bayes a₀ a₁) (bayes b₀ b₁) with H|H
    · rw [max_eq_right H]
      rcases le_total (bayes a₀ a₁) (bayes b₀ b₁-c) with K|K
      · rw [max_eq_right (by linarith only [K]),max_eq_right K];ring
      · rw [max_eq_left (by linarith only [K]),max_eq_left K];ring
    · rw [max_eq_left H,max_eq_left (by linarith only [H,C]),max_eq_left (by linarith only [H,C])];ring
  refine ⟨j₀,j₁,J₀,J₁,fun π=>?_⟩
  have K:=payoff_upper a₀ a₁ b₀ b₁ j₀ j₁ J₀ J₁ π c
  change payoff a₀ a₁ j₀ j₁ c π ≤ bayes a₀ a₁+∑ x,m x*max 0 (g x-c) at K
  linarith only [K,D,Eq]

theorem universal_cost_upper (a₀ a₁:X→ℝ) (b₀ b₁:Y→ℝ)
    (A₀:∀ x,0 ≤ a₀ x) (A₁:∀ x,0 ≤ a₁ x)
    (B₀:∀ y,0 ≤ b₀ y) (B₁:∀ y,0 ≤ b₁ y)
    (E₀:mass a₀=mass b₀) (E₁:mass a₁=mass b₁)
    (T:mass a₀+mass a₁=1) (c:ℝ) (C:0 ≤ c):
    ∃ j₀ j₁:X→Y→ℝ,Joint a₀ b₀ j₀ ∧ Joint a₁ b₁ j₁ ∧
      ∀ π:Plan X Y,payoff a₀ a₁ j₀ j₁ c π ≤ max (bayes a₀ a₁) (bayes b₀ b₁-c)+max 0 (c*(1-2*c)) := by
  obtain ⟨j₀,j₁,J₀,J₁,E⟩:=least_favorable_joint a₀ a₁ b₀ b₁ A₀ A₁ B₀ B₁ E₀ E₁
  let m:=cellMass a₀ a₁
  let g:=benefit a₀ a₁ j₀ j₁
  have M:∀ x,0 ≤ m x:=fun x=>(best_bounds a₀ a₁ b₀ b₁ j₀ j₁ J₀ J₁ x).1
  have G:∀ x,0 ≤ g x ∧ g x ≤ 1/2:=fun x=>(benefit_spec a₀ a₁ b₀ b₁ j₀ j₁ J₀ J₁ x).1
  have MT:∑ x,m x=1:=by
    unfold m cellMass
    rw [sum_add_distrib]
    exact T
  have V:∑ x,m x*g x=jointBayes j₀ j₁-bayes a₀ a₁:=by
    simp_rw [m,g,fun x=>(benefit_spec a₀ a₁ b₀ b₁ j₀ j₁ J₀ J₁ x).2,sum_sub_distrib]
    rfl
  rw [E] at V
  have D:=DecisionStoppingTiming.selective_waiting_cost_bound m g M MT G c C
  rw [V] at D
  have Eq:bayes a₀ a₁+max 0 (max (bayes a₀ a₁) (bayes b₀ b₁)-bayes a₀ a₁-c)=
      max (bayes a₀ a₁) (bayes b₀ b₁-c):=by
    rcases le_total (bayes a₀ a₁) (bayes b₀ b₁) with H|H
    · rw [max_eq_right H]
      rcases le_total (bayes a₀ a₁) (bayes b₀ b₁-c) with K|K
      · rw [max_eq_right (by linarith only [K]),max_eq_right K];ring
      · rw [max_eq_left (by linarith only [K]),max_eq_left K];ring
    · rw [max_eq_left H,max_eq_left (by linarith only [H,C]),max_eq_left (by linarith only [H,C])];ring
  refine ⟨j₀,j₁,J₀,J₁,fun π=>?_⟩
  have K:=payoff_upper a₀ a₁ b₀ b₁ j₀ j₁ J₀ J₁ π c
  change payoff a₀ a₁ j₀ j₁ c π ≤ bayes a₀ a₁+∑ x,m x*max 0 (g x-c) at K
  linarith only [K,D,Eq]


#print axioms universal_cost_upper
#print axioms universal_eighth_upper
end
end DecisionStoppingTiming.General
