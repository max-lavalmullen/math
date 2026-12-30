import MathProofs.DecisionStoppingTimingGeneralBound
namespace DecisionStoppingTiming.General
open Finset
noncomputable section
variable {X Y:Type*} [Fintype X] [Fintype Y]

def earlyPlan (a₀ a₁:X→ℝ):Plan X Y where
  stop0 x:=if a₁ x ≤ a₀ x then 1 else 0
  stop1 x:=if a₁ x ≤ a₀ x then 0 else 1
  wait _:=0
  terminal1 _ _:=0
  nonneg0 x:=by split_ifs <;> norm_num
  nonneg1 x:=by split_ifs <;> norm_num
  nonnegW _:=le_rfl
  total x:=by split_ifs <;> norm_num
  terminalBounds _ _:=by norm_num

def latePlan (b₀ b₁:Y→ℝ):Plan X Y where
  stop0 _:=0
  stop1 _:=0
  wait _:=1
  terminal1 _ y:=if b₀ y ≤ b₁ y then 1 else 0
  nonneg0 _:=le_rfl
  nonneg1 _:=le_rfl
  nonnegW _:=by norm_num
  total _:=by norm_num
  terminalBounds _ y:=by split_ifs <;> norm_num

theorem early_value (a₀ a₁:X→ℝ) (j₀ j₁:X→Y→ℝ) (c:ℝ):
    payoff a₀ a₁ j₀ j₁ c (earlyPlan a₀ a₁)=bayes a₀ a₁ := by
  unfold payoff bayes
  apply sum_congr rfl
  intro x _
  dsimp [earlyPlan]
  split_ifs with H
  · rw [max_eq_left H];ring
  · rw [max_eq_right (le_of_not_ge H)];ring

theorem late_value (a₀ a₁:X→ℝ) (b₀ b₁:Y→ℝ) (j₀ j₁:X→Y→ℝ)
    (J₀:Joint a₀ b₀ j₀) (J₁:Joint a₁ b₁ j₁) (T:mass a₀+mass a₁=1) (c:ℝ):
    payoff a₀ a₁ j₀ j₁ c (latePlan b₀ b₁)=bayes b₀ b₁-c := by
  unfold payoff
  simp only [latePlan,zero_mul,add_zero,one_mul,zero_add]
  rw [sum_sub_distrib,←mul_sum]
  have M:∑ x,cellMass a₀ a₁ x=1:=by
    unfold cellMass
    rw [sum_add_distrib];exact T
  rw [M,mul_one]
  congr 1
  rw [sum_comm]
  unfold bayes
  apply sum_congr rfl
  intro y _
  by_cases H:b₀ y ≤ b₁ y
  · simp [H,max_eq_right H,J₁.2.2 y]
  · simp [H,max_eq_left (le_of_not_ge H),J₀.2.2 y]

/-- The benchmark is an attainable common guarantee, not a
comparison with a decision maker who sees the future for free. -/
theorem benchmark_attained (a₀ a₁:X→ℝ) (b₀ b₁:Y→ℝ) (c:ℝ)
    (T:mass a₀+mass a₁=1):
    ∃ π:Plan X Y,∀ j₀ j₁:X→Y→ℝ,Joint a₀ b₀ j₀→Joint a₁ b₁ j₁→
      payoff a₀ a₁ j₀ j₁ c π=max (bayes a₀ a₁) (bayes b₀ b₁-c) := by
  rcases le_total (bayes a₀ a₁) (bayes b₀ b₁-c) with H|H
  · exact ⟨latePlan b₀ b₁,fun _ _ J₀ J₁=>(late_value _ _ _ _ _ _ J₀ J₁ T c).trans (max_eq_right H).symm⟩
  · exact ⟨earlyPlan a₀ a₁,fun _ _ _ _=>(early_value _ _ _ _ c).trans (max_eq_left H).symm⟩

#print axioms benchmark_attained
end
end DecisionStoppingTiming.General
