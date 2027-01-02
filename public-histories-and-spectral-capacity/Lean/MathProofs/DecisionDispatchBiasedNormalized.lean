import MathProofs.DecisionDispatchBiasedOperationalUpper
import MathProofs.DecisionDispatchDiagonalCutoff
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
def biasedScale (p:ℝ) (n:ℕ):ℝ:=Real.sqrt ((n:ℝ)*(p*(1-p)))
def biasedNormalizedFact {n:ℕ} (p:ℝ) (x:Fin n→Bool):ℝ:=centeredSum p x/biasedScale p n
def biasedNormalizedMonic {n:ℕ} (p:ℝ) (j:ℕ) (x:Fin n→Bool):ℝ:=centeredMonic p j x/(biasedScale p n)^j
def biasedDiagonal (p:ℝ) (n j:ℕ):ℝ:=(1-2*p)*(j:ℝ)/biasedScale p n
theorem biased_normalized_zero {n:ℕ} (p:ℝ) (x:Fin n→Bool):biasedNormalizedMonic p 0 x=1:=by
  simp [biasedNormalizedMonic,centered_monic_zero]
theorem biased_normalized_one {n:ℕ} (p:ℝ) (x:Fin n→Bool):biasedNormalizedMonic p 1 x=biasedNormalizedFact p x:=by
  simp [biasedNormalizedMonic,biasedNormalizedFact,centeredSum,centered_monic_one]
theorem biased_normalized_outside {n:ℕ} (p:ℝ) (j:ℕ) (x:Fin n→Bool) (hj:n<j):
    biasedNormalizedMonic p j x=0:=by
  unfold biasedNormalizedMonic centeredMonic centeredLevel
  rw [Finset.powersetCard_eq_empty.mpr (by simpa using hj)]
  simp
theorem biased_normalized_recurrence {n:ℕ} (p:ℝ) (hp:0<p) (hp1:p<1) (hn:0<n)
    (j:ℕ) (hj:j≤n) (x:Fin n→Bool):
    biasedNormalizedFact p x*biasedNormalizedMonic p j x=
      (if j=0 then 0 else normalizedKrawWeight n j*biasedNormalizedMonic p (j-1) x)+
      biasedDiagonal p n j*biasedNormalizedMonic p j x+biasedNormalizedMonic p (j+1) x:=by
  cases j with
  | zero=>simp [biased_normalized_zero,biased_normalized_one,biasedDiagonal]
  | succ j=>
    have N:0<(n:ℝ):=by exact_mod_cast hn
    have V:0<p*(1-p):=mul_pos hp (sub_pos.mpr hp1)
    have R:biasedScale p n≠0:=ne_of_gt (Real.sqrt_pos.2 (mul_pos N V))
    have T:(biasedScale p n)^2=(n:ℝ)*(p*(1-p)):=Real.sq_sqrt (mul_nonneg N.le V.le)
    have H:=centered_monic_recurrence p j x (by simpa using (show j≤n by omega))
    simp only [Fintype.card_fin] at H
    change centeredMonic p (j+2) x=(centeredSum p x-(1-2*p)*(j+1:ℕ))*centeredMonic p (j+1) x-
       p*(1-p)*((j:ℝ)+1)*((n:ℝ)-(j:ℝ))*centeredMonic p j x at H
    have D:normalizedKrawWeight n (j+1)=p*(1-p)*((j:ℝ)+1)*((n:ℝ)-(j:ℝ))/(biasedScale p n)^2:=by
      rw [T]
      unfold normalizedKrawWeight
      push_cast
      field_simp [N.ne',V.ne']
      ring
    unfold biasedNormalizedFact biasedNormalizedMonic biasedDiagonal
    rw [D]
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    rw [show (j+1+1:ℕ)=j+2 by omega,H]
    field_simp [R]
    push_cast
    ring

theorem biased_normalized_expect {n:ℕ} {Ω:Type} [Fintype Ω] (p:ℝ) (μ:Ω→ℝ)
    (F:Ω→Fin n→Bool) (k j:ℕ) (ms:∑ ω,μ ω=1) (M:biasedMoments p μ F k) (hj:j≤k):
    (∑ ω,μ ω*biasedNormalizedMonic p j (F ω))=if j=0 then 1 else 0:=by
  by_cases hz:j=0
  · subst j;simp [biased_normalized_zero,ms]
  · rw [if_neg hz]
    unfold biasedNormalizedMonic centeredMonic centeredLevel
    calc
      _=∑ ω,∑ S∈(univ:Finset (Fin n)).powersetCard j,
          ((j.factorial:ℝ)*(biasedScale p n^j)⁻¹)*(μ ω*centeredProduct p S (F ω)):=by
        apply sum_congr rfl;intro ω _
        simp only [div_eq_mul_inv,←mul_sum,←sum_mul]
        ring
      _=((j.factorial:ℝ)*(biasedScale p n^j)⁻¹)*
          ∑ S∈(univ:Finset (Fin n)).powersetCard j,∑ ω,μ ω*centeredProduct p S (F ω):=by
        rw [sum_comm,mul_sum];apply sum_congr rfl;intro S _;rw [mul_sum]
      _=0:=by
        have H:∀ S∈(univ:Finset (Fin n)).powersetCard j,(∑ ω,μ ω*centeredProduct p S (F ω))=0:=by
          intro S hs
          have c:S.card=j:=(mem_powersetCard.mp hs).2
          exact M S (card_pos.mp (by omega)) (by omega)
        rw [sum_eq_zero H,mul_zero]
#print axioms biased_normalized_zero
#print axioms biased_normalized_one
#print axioms biased_normalized_outside
#print axioms biased_normalized_recurrence
#print axioms biased_normalized_expect
end
end DecisionDispatch
