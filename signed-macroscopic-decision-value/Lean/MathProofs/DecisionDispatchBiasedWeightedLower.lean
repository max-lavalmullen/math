import MathProofs.DecisionDispatchBiasedAssembly
namespace DecisionDispatch
open Finset
noncomputable section
variable {I:Type} [Fintype I]
/-- A weighted macroscopic law converts into raw tail masses; discard the
atom at zero, which contributes to neither localized payoff nor balance. -/
def biasedRawWeight (s:ℕ) (w t:I → ℝ) (i:I):ℝ:=if t i=0 then 0 else w i/(t i)^(2*s)
theorem biased_raw_weight_conversion (s:ℕ) (hs:0<s) (w t:I → ℝ) (hw:∀ i,0 ≤ w i):
    (∀ i,0 ≤ biasedRawWeight s w t i) ∧
    (∑ i,biasedRawWeight s w t i*(t i)^(2*s))=∑ i,w i*(if t i=0 then 0 else 1) ∧
    (∑ i,biasedRawWeight s w t i*(t i)^(2*s+1))=∑ i,w i*t i ∧
    (∀ g:ℝ → ℝ,g 0=0  →  (∑ i,biasedRawWeight s w t i*((t i)^(2*s)*g (t i)))=∑ i,w i*g (t i)):=by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    unfold biasedRawWeight
    split
    · exact le_rfl
    · apply div_nonneg (hw i)
      rw [show 2*s=s*2 by omega,pow_mul]
      positivity
  · apply sum_congr rfl
    intro i _
    by_cases h:t i=0
    · simp [biasedRawWeight,h]
    · simp only [biasedRawWeight,h,if_false,mul_one]
      exact div_mul_cancel₀ _ (pow_ne_zero _ h)
  · apply sum_congr rfl
    intro i _
    by_cases h:t i=0
    · simp [biasedRawWeight,h]
    · simp only [biasedRawWeight,h,if_false,pow_succ]
      rw [←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ h)]
  · intro g g0
    apply sum_congr rfl
    intro i _
    by_cases h:t i=0
    · simp [biasedRawWeight,h,g0]
    · simp only [biasedRawWeight,h,if_false]
      rw [←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ h)]
theorem biased_raw_budget_le (s:ℕ) (hs:0<s) (w t:I → ℝ) (hw:∀ i,0 ≤ w i):
    (∑ i,biasedRawWeight s w t i*(t i)^(2*s)) ≤ ∑ i,w i:=by
  rw [(biased_raw_weight_conversion s hs w t hw).2.1]
  apply sum_le_sum
  intro i _
  by_cases h:t i=0 <;> simp [h,hw i]
#print axioms biased_raw_weight_conversion
#print axioms biased_raw_budget_le
end
end DecisionDispatch
