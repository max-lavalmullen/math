import MathProofs.DecisionDispatchFourierCriterion
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
def toggleSet (S:Finset J) (j:J):Finset J:=if j∈S then S.erase j else insert j S
theorem toggle_card (S:Finset J) (j:J):(toggleSet S j).card ≤ S.card+1:=by
  unfold toggleSet;split
  · exact (card_erase_le).trans (by omega)
  · rw [card_insert_of_notMem ‹j∉S›]
theorem walsh_toggle (S:Finset J) (j:J) (x:J→Bool):
    walsh (toggleSet S j) x=bitSign (x j)*walsh S x := by
  by_cases hj:j∈S
  · have E:insert j (S.erase j)=S:=insert_erase hj
    have H:walsh S x=bitSign (x j)*walsh (S.erase j) x:=by
      conv_lhs=>rw [←E]
      unfold walsh;rw [prod_insert (notMem_erase _ _)]
    rw [toggleSet,if_pos hj,H]
    cases b:x j <;> norm_num [bitSign,b]
  · rw [toggleSet,if_neg hj];unfold walsh;rw [prod_insert hj]
def tupleParity : (p:ℕ)→(Fin p→J)→Finset J
  | 0,_=>∅
  | p+1,f=>toggleSet (tupleParity p (fun i=>f i.succ)) (f 0)
theorem tuple_parity_card (p:ℕ) (f:Fin p→J):(tupleParity p f).card ≤ p:=by
  induction p with
  | zero => simp [tupleParity]
  | succ p ih =>
    change (toggleSet (tupleParity p (fun i=>f i.succ)) (f 0)).card ≤ p+1
    exact (toggle_card _ _).trans (by have H:=ih (fun i=>f i.succ);omega)
theorem tuple_parity_value (p:ℕ) (f:Fin p→J) (x:J→Bool):
    (∏ i:Fin p,bitSign (x (f i)))=walsh (tupleParity p f) x := by
  induction p with
  | zero => simp [tupleParity,walsh]
  | succ p ih =>
    rw [Fin.prod_univ_succ,tupleParity,walsh_toggle,ih]
theorem sum_sign_power (x:J→Bool) (p:ℕ):
    (∑ i:J,bitSign (x i))^p = ∑ f:Fin p→J,walsh (tupleParity p f) x := by
  have H:(∏ _i:Fin p,∑ j:J,bitSign (x j))=∑ f:Fin p→J,∏ i,bitSign (x (f i)):=Fintype.prod_sum _
  simpa only [prod_const,card_univ,Fintype.card_fin,tuple_parity_value] using H
/-- Uniform marginals through degree k imply exact matching of all powers of
the total sign through k. No exchangeability assumption. -/
theorem low_marginal_power_match (μ:Ω→ℝ) (F:Ω→J→Bool) (k p:ℕ)
    (ps:∑ ω,μ ω=1) (M:momentsUniform μ F k) (hp:p ≤ k):
    (∑ ω,μ ω*(∑ i:J,bitSign (F ω i))^p)=
    ∑ x:J→Bool,uniformFacts x*(∑ i:J,bitSign (x i))^p := by
  simp_rw [sum_sign_power,mul_sum]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun x f=>uniformFacts x*walsh (tupleParity p f) x)]
  apply sum_congr rfl;intro f _
  by_cases S:tupleParity p f=∅
  · simp [S,walsh,ps,uniform_facts_sum]
  · rw [M _ (nonempty_iff_ne_empty.mpr S) ((tuple_parity_card p f).trans hp)]
    exact (walsh_uniform_zero _ (nonempty_iff_ne_empty.mpr S)).symm
#print axioms toggle_card
#print axioms walsh_toggle
#print axioms tuple_parity_card
#print axioms tuple_parity_value
#print axioms sum_sign_power
#print axioms low_marginal_power_match
end
end DecisionDispatch
