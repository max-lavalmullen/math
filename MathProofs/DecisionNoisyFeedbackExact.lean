import MathProofs.DecisionNoisyFeedbackRealize
import MathProofs.DecisionNoisyFeedbackOperational
namespace DecisionNoisyFeedback
open Finset
open DecisionFeedback (Incidence Context incidence_card)
noncomputable section
variable {X:Type} [Fintype X] [DecidableEq X] [Nonempty X]

def optimalTotal (a:ℝ) (n:ℕ) : Fin (n+1) :=
  Classical.choose (exists_max_image univ (fun t:Fin (n+1)=>bscBalancedScore a n t.val) univ_nonempty)
def maxBSCScore (a:ℝ) (n:ℕ) : ℝ := bscBalancedScore a n (optimalTotal a n).val

theorem maxBSCScore_bound (a:ℝ) (n t:ℕ) (H:t≤n) :
    bscBalancedScore a n t ≤ maxBSCScore a n :=
  (Classical.choose_spec (exists_max_image univ (fun t:Fin (n+1)=>bscBalancedScore a n t.val) univ_nonempty)).2 ⟨t,by omega⟩ (mem_univ _)

def bscValue (a:ℝ) (n:ℕ) : ℝ :=
  ((n.choose 2:ℝ)+maxBSCScore a n)/(2*(n.choose 2:ℝ))

theorem greedy_exact_counts (a:ℝ) (A:1/2≤a) (B:a≤1) (e:Fin 2→X→Fin 2) :
    uniformScore (k:=2) (bsc a) (greedy (bsc a) e)=
      (((Fintype.card X).choose 2:ℝ)+
      bscScore a (labelCount (encodeLabel e) 0) (labelCount (encodeLabel e) 1)
      (labelCount (encodeLabel e) 2) (labelCount (encodeLabel e) 3))/
      (2*((Fintype.card X).choose 2:ℝ)) := by
  unfold uniformScore
  rw [inc_sum_context,incidence_card,Nat.cast_mul]
  norm_num
  rw [mul_comm]
  congr 1
  calc
    _ = ∑ H:Context X 2,branchScore (bsc a) e H.val (bestFeedback (bsc a) e H.val) := by
      apply sum_congr rfl;intro H _
      exact context_total_attained (bsc a) (bsc_nonneg a (by linarith) B) e H.val (card_pos.mp (by rw [H.prop];omega))
    _ = _ := context_count_sum a A B e

theorem greedy_bsc_upper (a:ℝ) (A:1/2≤a) (B:a≤1) (e:Fin 2→X→Fin 2) :
    uniformScore (k:=2) (bsc a) (greedy (bsc a) e)≤bscValue a (Fintype.card X) := by
  rw [greedy_exact_counts a A B]
  unfold bscValue
  apply div_le_div_of_nonneg_right _ (by positivity)
  let l:=encodeLabel e
  have C:labelCount l 0+labelCount l 1+labelCount l 2+labelCount l 3=Fintype.card X:=by
    simpa only [Fin.sum_univ_four] using labelCount_sum l
  have U:=bsc_balanced_bound a A (labelCount l 0) (labelCount l 1) (labelCount l 2) (labelCount l 3)
  rw [C] at U
  have T:labelCount l 0+labelCount l 1≤Fintype.card X:=by omega
  exact add_le_add_left (U.trans (maxBSCScore_bound a _ _ T)) _

theorem greedy_bsc_attained (a:ℝ) (A:1/2≤a) (B:a≤1) :
    ∃ e:Fin 2→X→Fin 2,uniformScore (k:=2) (bsc a) (greedy (bsc a) e)=bscValue a (Fintype.card X) := by
  let n:=Fintype.card X
  let t:ℕ:=(optimalTotal a n).val
  have H:t≤n:=by have :=(optimalTotal a n).isLt;omega
  obtain ⟨u,v,w,z,C,T,E⟩:=bsc_balanced_attained a n t H
  obtain ⟨e,E0,E1,E2,E3⟩:=counts_realized (X:=X) u v w z C
  refine ⟨e,?_⟩
  rw [greedy_exact_counts a A B,E0,E1,E2,E3,E]
  rfl

theorem bsc_bestValue (a:ℝ) (A:1/2≤a) (B:a≤1) :
    bestValue (X:=X) (M:=Fin 2) (bsc a) 2=bscValue a (Fintype.card X) := by
  apply le_antisymm
  · exact greedy_bsc_upper a A B (bestEncoder (bsc a) 2)
  · obtain ⟨e,E⟩:=greedy_bsc_attained (X:=X) a A B
    rw [←E]
    exact pure_noisy_upper (bsc a) (bsc_nonneg a (by linarith) B) (greedy (bsc a) e) 2 (by omega)

theorem actual_bsc_upper {S:Type} [Fintype S] (a:ℝ) (A:1/2≤a) (B:a≤1)
    (p:S→StochasticProtocol X (Fin 2) (Fin 2) (Fin 2)) (w:S→ℝ)
    (WN:∀ s,0≤w s) (WS:∑ s,w s=1) (I:Nonempty (Incidence X 2)) (R:ℝ)
    (H:∀ i:Incidence X 2,R≤∑ s,w s*stochPay (bsc a) (p s) i.val.1 i.val.2) :
    R≤bscValue a (Fintype.card X) := by
  rw [←bsc_bestValue (X:=X) a A B]
  exact shared_upper (bsc a) (bsc_nonneg a (by linarith) B) p w WN WS 2 (by omega) I R H

theorem actual_bsc_attained (a:ℝ) (A:1/2≤a) (B:a≤1) :
    ∃ p:Equiv.Perm X→StochasticProtocol X (Fin 2) (Fin 2) (Fin 2),
      ∀ i:Incidence X 2,
        (∑ σ,stochPay (bsc a) (p σ) i.val.1 i.val.2)/(Fintype.card (Equiv.Perm X):ℝ)=
          bscValue a (Fintype.card X) := by
  rw [←bsc_bestValue (X:=X) a A B]
  exact stochastic_attained (bsc a) 2

#print axioms bsc_bestValue
#print axioms actual_bsc_upper
#print axioms actual_bsc_attained
#print axioms greedy_exact_counts
#print axioms greedy_bsc_upper
#print axioms greedy_bsc_attained
end
end DecisionNoisyFeedback
