import MathProofs.OrderValueLimit
import MathProofs.OrderValueScale
namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

/-- A finite law slightly above the mean ceiling can be scaled down at a uniformly small cost. -/
theorem cap_mean_uniform {n : ℕ} (X : Law n) {e : ℝ} (he : 0≤e) (hX : mu X≤1+e) :
    ∃ Y : Law n, mu Y≤1 ∧ ∀ t, stop Y t≤stop X t ∧ stop X t≤stop Y t+e := by
  by_cases m : mu X≤1
  · exact ⟨X,m,fun _ => ⟨le_rfl,le_add_of_nonneg_right he⟩⟩
  let s := 1/mu X
  have p : 0<mu X := by linarith
  have s0 : 0≤s := div_nonneg zero_le_one p.le
  have s1 : s≤1 := (div_le_one p).mpr (le_of_not_ge m)
  have sM : s*mu X=1 := div_mul_cancel₀ _ p.ne'
  let Y := scaleLaw s s0 X
  refine ⟨Y,(mu_scale X s s0).trans_le (sM.trans_le le_rfl),fun t => ⟨?_,?_⟩⟩
  · unfold stop Y
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left
        (max_le_max_right t (mul_le_of_le_one_left (X.xp i) s1)) (X.pp i)
  · have L : stop X t≤stop Y t+(1-s)*mu X := by
      unfold stop mu Y
      rw [mul_sum,←sum_add_distrib]
      apply sum_le_sum
      intro i _
      change X.p i*max (X.x i) t ≤ X.p i*max (s*X.x i) t+(1-s)*(X.p i*X.x i)
      rw [show (1-s)*(X.p i*X.x i)=X.p i*((1-s)*X.x i) by ring,←mul_add]
      apply mul_le_mul_of_nonneg_left _ (X.pp i)
      have a := le_max_left (s*X.x i) t
      have b := le_max_right (s*X.x i) t
      have c := mul_nonneg (sub_nonneg.mpr s1) (X.xp i)
      exact max_le (by nlinarith only [a]) (by linarith only [b,c])
    exact L.trans (add_le_add_left (by linarith only [sM,hX]) _)

#print axioms cap_mean_uniform
end
end OrderValue
