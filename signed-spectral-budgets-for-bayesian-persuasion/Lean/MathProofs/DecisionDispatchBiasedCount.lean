import MathProofs.DecisionDispatchBiasedIIDMass
import MathProofs.DecisionDispatchBiasedGrid
import MathProofs.DecisionDispatchBiasedOperationalUpper
namespace DecisionDispatch
open Finset
noncomputable section
def biasedCountFact (n j:ℕ) (i:Fin n):Bool:=decide (i.val<j)
theorem biased_count_fact_sum (p:ℝ) (n j:ℕ) (hj:j≤n):
    centeredSum p (biasedCountFact n j)=(j:ℝ)-(n:ℝ)*p:=by
  unfold centeredSum centeredBit
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have H:(∑ i:Fin n,bernBit (biasedCountFact n j i))=(j:ℝ):=by
    simp only [bernBit,biasedCountFact,decide_eq_true_eq]
    rw [Fin.sum_univ_eq_sum_range (fun x:ℕ=>if x<j then (1:ℝ) else 0)]
    calc
      _=∑ i∈range j,(if i<j then (1:ℝ) else 0):=by
        symm
        apply sum_subset (range_mono hj)
        intro i hi hj'
        simp [show ¬i<j from fun h=>hj' (mem_range.mpr h)]
      _=_:=by
        rw [sum_congr rfl (fun i hi=>if_pos (mem_range.mp hi))]
        simp
  rw [H]
variable {Ω:Type} [Fintype Ω]
theorem biased_unnormalize_moments (p:ℝ) (n k:ℕ) (hn:0<n) (μ:Ω→ℝ) (F:Ω→Fin n→Bool)
    (H:∀ j:ℕ,j≤k→(∑ ω,μ ω*(centeredSum p (F ω)/Real.sqrt (n:ℝ))^j)=
      ∑ x:Fin n→Bool,biasedIIDMass p x*(centeredSum p x/Real.sqrt (n:ℝ))^j):
    ∀ j:ℕ,j≤k→(∑ ω,μ ω*(centeredSum p (F ω))^j)=
      ∑ x:Fin n→Bool,biasedIIDMass p x*(centeredSum p x)^j:=by
  intro j hj
  have R:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have A(y:ℝ):y^j=(Real.sqrt (n:ℝ))^j*(y/Real.sqrt (n:ℝ))^j:=by
    rw [←mul_pow];congr 1;field_simp
  calc
    _=(Real.sqrt (n:ℝ))^j*(∑ ω,μ ω*(centeredSum p (F ω)/Real.sqrt (n:ℝ))^j):=by
      rw [mul_sum];apply sum_congr rfl;intro ω _
      conv_lhs=>rw [A (centeredSum p (F ω))]
      ring
    _=_:=by
      rw [H j hj,mul_sum];apply sum_congr rfl;intro x _
      conv_rhs=>rw [A (centeredSum p x)]
      ring
#print axioms biased_count_fact_sum
#print axioms biased_unnormalize_moments
end
end DecisionDispatch
