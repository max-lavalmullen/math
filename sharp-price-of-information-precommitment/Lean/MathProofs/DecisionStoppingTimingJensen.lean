import Mathlib
namespace DecisionStoppingTiming
open Finset
noncomputable section

/-- For any bounded conditional value of waiting, the selective-waiting
advantage over the best unconditional timing is at most 1/8 on the
correct-classification scale. This is the sharp Jensen gap of the call
payoff over [0,1/2]. -/
theorem selective_waiting_bound {ι:Type*} [Fintype ι]
    (p g:ι→ℝ) (P:∀ i,0 ≤ p i) (Pm:∑ i,p i=1)
    (G:∀ i,0 ≤ g i ∧ g i ≤ 1/2) (c:ℝ) (C:0 ≤ c) :
    (∑ i,p i*max 0 (g i-c))-max 0 ((∑ i,p i*g i)-c) ≤ 1/8 := by
  let m:=∑ i,p i*g i
  by_cases H:c≤1/2
  · have U(i:ι):max 0 (g i-c) ≤ (1-2*c)*g i:=by
      apply max_le
      · exact mul_nonneg (by linarith) (G i).1
      · have K:=mul_nonneg C (show 0≤1-2*g i by linarith [(G i).2])
        nlinarith only [K]
    have V:(∑ i,p i*max 0 (g i-c)) ≤ (1-2*c)*m:=by
      calc
        _ ≤ ∑ i,p i*((1-2*c)*g i):=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (U i) (P i)
        _ = _ := by dsimp [m]; rw [mul_sum];apply sum_congr rfl;intro i _;ring
    have K:c*(1-2*c) ≤ 1/8:=by nlinarith [sq_nonneg (c-1/4)]
    change (∑ i,p i*max 0 (g i-c))-max 0 (m-c) ≤ 1/8
    rcases le_total m c with M|M
    · rw [max_eq_left (sub_nonpos.mpr M)]
      have L:=mul_le_mul_of_nonneg_left M (show 0≤1-2*c by linarith)
      nlinarith only [V,K,L]
    · rw [max_eq_right (sub_nonneg.mpr M)]
      have L:=mul_le_mul_of_nonneg_left M C
      nlinarith only [V,K,L]
  · have L(i:ι):max 0 (g i-c)=0:=max_eq_left (sub_nonpos.mpr ((G i).2.trans (le_of_not_ge H)))
    simp_rw [L,mul_zero,sum_const_zero]
    have M:=le_max_left (0:ℝ) (m-c)
    change 0-max 0 (m-c) ≤ 1/8
    linarith

theorem selective_waiting_cost_bound {ι:Type*} [Fintype ι]
    (p g:ι→ℝ) (P:∀ i,0 ≤ p i) (Pm:∑ i,p i=1)
    (G:∀ i,0 ≤ g i ∧ g i ≤ 1/2) (c:ℝ) (C:0 ≤ c) :
    (∑ i,p i*max 0 (g i-c))-max 0 ((∑ i,p i*g i)-c) ≤ max 0 (c*(1-2*c)) := by
  let m:=∑ i,p i*g i
  by_cases H:c≤1/2
  · have U(i:ι):max 0 (g i-c) ≤ (1-2*c)*g i:=by
      apply max_le
      · exact mul_nonneg (by linarith) (G i).1
      · have K:=mul_nonneg C (show 0≤1-2*g i by linarith [(G i).2])
        nlinarith only [K]
    have V:(∑ i,p i*max 0 (g i-c)) ≤ (1-2*c)*m:=by
      calc
        _ ≤ ∑ i,p i*((1-2*c)*g i):=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (U i) (P i)
        _ = _ := by dsimp [m]; rw [mul_sum];apply sum_congr rfl;intro i _;ring
    have K:c*(1-2*c) ≤ max 0 (c*(1-2*c)):=le_max_right _ _
    change (∑ i,p i*max 0 (g i-c))-max 0 (m-c) ≤ max 0 (c*(1-2*c))
    rcases le_total m c with M|M
    · rw [max_eq_left (sub_nonpos.mpr M)]
      have L:=mul_le_mul_of_nonneg_left M (show 0≤1-2*c by linarith)
      nlinarith only [V,K,L]
    · rw [max_eq_right (sub_nonneg.mpr M)]
      have L:=mul_le_mul_of_nonneg_left M C
      nlinarith only [V,K,L]
  · have L(i:ι):max 0 (g i-c)=0:=max_eq_left (sub_nonpos.mpr ((G i).2.trans (le_of_not_ge H)))
    simp_rw [L,mul_zero,sum_const_zero]
    have M:=le_max_left (0:ℝ) (m-c)
    change 0-max 0 (m-c) ≤ max 0 (c*(1-2*c))
    have N:=le_max_left (0:ℝ) (c*(1-2*c))
    linarith only [M,N]


#print axioms selective_waiting_cost_bound
#print axioms selective_waiting_bound
end
end DecisionStoppingTiming
