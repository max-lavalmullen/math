import MathProofs.DecisionDispatchBiasedIIDMass
import MathProofs.DecisionDispatchBiasedOperationalUpper
import Mathlib.Algebra.Polynomial.Degree.Operations
namespace DecisionDispatch
open Finset Polynomial
noncomputable section
def biasedPoly (p:ℝ) (n:ℕ):ℕ→ℝ[X]
  | 0=>1
  | 1=>X
  | j+2=>(X-C ((1-2*p)*(j+1:ℕ)))*biasedPoly p n (j+1)-
    C (p*(1-p)*((j:ℝ)+1)*((n:ℝ)-(j:ℝ)))*biasedPoly p n j
theorem biased_poly_eval {n:ℕ} (p:ℝ) (j:ℕ) (x:Fin n→Bool) (hj:j≤n):
    (biasedPoly p n j).eval (centeredSum p x)=centeredMonic p j x:=by
  induction j using Nat.twoStepInduction with
  | zero=>simp [biasedPoly,centered_monic_zero]
  | one=>simp [biasedPoly,centered_monic_one,centeredSum]
  | more j ih ih2=>
    rw [biasedPoly,eval_sub,eval_mul,eval_mul,eval_sub,eval_X,eval_C,eval_C,
      ih (by omega),ih2 (by omega)]
    simpa [centeredSum] using (centered_monic_recurrence p j x (by simpa using (show j≤n by omega))).symm
theorem biased_poly_natDegree (p:ℝ) (n j:ℕ):(biasedPoly p n j).natDegree≤j:=by
  induction j using Nat.twoStepInduction with
  | zero=>simp [biasedPoly]
  | one=>simp [biasedPoly]
  | more j ih ih2=>
    rw [biasedPoly]
    apply (natDegree_sub_le_of_le (m:=j+2) (n:=j+2) ?_ ?_).trans (by simp)
    · have H:(X-C ((1-2*p)*(j+1:ℕ))).natDegree≤1:=by
        exact (natDegree_sub_le_of_le (m:=1) (n:=1) (by simp) (by rw [natDegree_C]; omega)).trans (by omega)
      exact (natDegree_mul_le_of_le H ih2).trans (by omega)
    · have H:natDegree (C (p*(1-p)*((j:ℝ)+1)*((n:ℝ)-(j:ℝ))))≤0:=by rw [natDegree_C]
      exact (natDegree_mul_le_of_le H ih).trans (by omega)
variable {Ω:Type} [Fintype Ω]
theorem biased_polynomial_expect_match {n:ℕ} (p:ℝ) (μ:Ω→ℝ) (F:Ω→Fin n→Bool) (k:ℕ)
    (powers:∀ j:ℕ,j≤k→(∑ ω,μ ω*(centeredSum p (F ω))^j)=
      ∑ x:Fin n→Bool,biasedIIDMass p x*(centeredSum p x)^j)
    (P:ℝ[X]) (hp:P.natDegree≤k):
    (∑ ω,μ ω*P.eval (centeredSum p (F ω)))=
      ∑ x:Fin n→Bool,biasedIIDMass p x*P.eval (centeredSum p x):=by
  simp only [eval_eq_sum_range, mul_sum]
  rw [sum_comm (s:=univ) (t:=range (P.natDegree+1)),sum_comm (s:=univ) (t:=range (P.natDegree+1))]
  apply sum_congr rfl;intro j hj
  have h:j≤k:=by have A:=mem_range.mp hj;omega
  calc
    _=P.coeff j*(∑ ω,μ ω*(centeredSum p (F ω))^j):=by
      rw [mul_sum];apply sum_congr rfl;intro x _;ring
    _=_:=by rw [powers j h,mul_sum];apply sum_congr rfl;intro x _;ring
#print axioms biased_poly_eval
#print axioms biased_poly_natDegree
#print axioms biased_polynomial_expect_match
end
end DecisionDispatch
