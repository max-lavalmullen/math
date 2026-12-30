import MathProofs.DecisionStoppingTimingWeightedCost
import MathProofs.DecisionStoppingTimingBenchmark
namespace DecisionStoppingTiming.General
open Finset
noncomputable section
variable {X Y:Type*} [Fintype X] [Fintype Y]

theorem weighted_early_value (a₀ a₁:X→ℝ) (j₀ j₁:X→Y→ℝ) (d₀ d₁ c:ℝ):
    weightedPay a₀ a₁ j₀ j₁ d₀ d₁ c (earlyPlan (scale d₀ a₀) (scale d₁ a₁))=bayes (scale d₀ a₀) (scale d₁ a₁):=by
  unfold weightedPay bayes
  apply sum_congr rfl
  intro x _
  dsimp [earlyPlan,scale]
  split_ifs with H
  · rw [max_eq_left H];ring
  · rw [max_eq_right (le_of_not_ge H)];ring

theorem weighted_late_value (a₀ a₁:X→ℝ) (b₀ b₁:Y→ℝ) (j₀ j₁:X→Y→ℝ)
    (J₀:Joint a₀ b₀ j₀) (J₁:Joint a₁ b₁ j₁) (T:mass a₀+mass a₁=1) (d₀ d₁ c:ℝ):
    weightedPay a₀ a₁ j₀ j₁ d₀ d₁ c (latePlan (scale d₀ b₀) (scale d₁ b₁))=
      bayes (scale d₀ b₀) (scale d₁ b₁)-c := by
  unfold weightedPay
  simp only [latePlan,zero_mul,add_zero,one_mul,zero_add]
  rw [sum_sub_distrib,←mul_sum]
  have M:∑ x,cellMass a₀ a₁ x=1:=by
    unfold cellMass
    rw [sum_add_distrib];exact T
  rw [M,mul_one]
  congr 1
  rw [sum_comm]
  unfold bayes scale
  apply sum_congr rfl
  intro y _
  by_cases H:d₀*b₀ y ≤ d₁*b₁ y
  · simp only [H,if_true,sub_self,zero_mul,one_mul,zero_add,max_eq_right H,←mul_sum,J₁.2.2]
  · simp only [H,if_false,sub_zero,zero_mul,one_mul,add_zero,max_eq_left (le_of_not_ge H),←mul_sum,J₀.2.2]

theorem weighted_benchmark_attained (a₀ a₁:X→ℝ) (b₀ b₁:Y→ℝ) (d₀ d₁ c:ℝ)
    (T:mass a₀+mass a₁=1):
    ∃ π:Plan X Y,∀ j₀ j₁:X→Y→ℝ,Joint a₀ b₀ j₀→Joint a₁ b₁ j₁→
      weightedPay a₀ a₁ j₀ j₁ d₀ d₁ c π=
        max (bayes (scale d₀ a₀) (scale d₁ a₁)) (bayes (scale d₀ b₀) (scale d₁ b₁)-c) := by
  rcases le_total (bayes (scale d₀ a₀) (scale d₁ a₁)) (bayes (scale d₀ b₀) (scale d₁ b₁)-c) with H|H
  · exact ⟨latePlan _ _,fun _ _ J₀ J₁=>(weighted_late_value _ _ _ _ _ _ J₀ J₁ T d₀ d₁ c).trans (max_eq_right H).symm⟩
  · exact ⟨earlyPlan _ _,fun _ _ _ _=>(weighted_early_value _ _ _ _ d₀ d₁ c).trans (max_eq_left H).symm⟩
#print axioms weighted_benchmark_attained
end
end DecisionStoppingTiming.General
