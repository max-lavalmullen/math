import MathProofs.DecisionNoisyFeedbackRealize
import MathProofs.DecisionNoisyFeedbackGeneralBalance
import MathProofs.DecisionNoisyFeedbackOperational
namespace DecisionNoisyFeedback
open Finset
open DecisionFeedback (Incidence Context incidence_card)
noncomputable section
variable {X:Type} [Fintype X] [DecidableEq X] [Nonempty X]

def generalOptimalTotal (a b:ℝ) (n:ℕ) : Fin (n+1) :=
  Classical.choose (exists_max_image univ (fun t:Fin (n+1)=>generalBalancedScore a b n t.val) univ_nonempty)
def maxGeneralScore (a b:ℝ) (n:ℕ) : ℝ := generalBalancedScore a b n (generalOptimalTotal a b n).val

theorem maxGeneralScore_bound (a b:ℝ) (n t:ℕ) (H:t≤n) :
    generalBalancedScore a b n t ≤ maxGeneralScore a b n :=
  (Classical.choose_spec (exists_max_image univ (fun t:Fin (n+1)=>generalBalancedScore a b n t.val) univ_nonempty)).2 ⟨t,by omega⟩ (mem_univ _)

def generalValue (a b:ℝ) (n:ℕ) : ℝ :=
  ((n.choose 2:ℝ)+maxGeneralScore a b n)/(2*(n.choose 2:ℝ))

theorem general_greedy_counts (a b:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1) (H:1≤a+b) (e:Fin 2→X→Fin 2) :
    uniformScore (k:=2) (binaryChannel a b) (greedy (binaryChannel a b) e)=
      (((Fintype.card X).choose 2:ℝ)+
      generalScore a b (labelCount (encodeLabel e) 0) (labelCount (encodeLabel e) 1)
      (labelCount (encodeLabel e) 2) (labelCount (encodeLabel e) 3))/
      (2*((Fintype.card X).choose 2:ℝ)) := by
  unfold uniformScore
  rw [inc_sum_context,incidence_card,Nat.cast_mul]
  norm_num
  rw [mul_comm]
  congr 1
  calc
    _ = ∑ H:Context X 2,branchScore (binaryChannel a b) e H.val (bestFeedback (binaryChannel a b) e H.val) := by
      apply sum_congr rfl;intro H _
      exact context_total_attained (binaryChannel a b) (channel_nonneg a b A A' B B') e H.val (card_pos.mp (by rw [H.prop];omega))
    _ = _ := general_context_count_sum a b A A' B B' H e

theorem general_greedy_upper (a b:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1) (H:1≤a+b) (e:Fin 2→X→Fin 2) :
    uniformScore (k:=2) (binaryChannel a b) (greedy (binaryChannel a b) e)≤generalValue a b (Fintype.card X) := by
  rw [general_greedy_counts a b A A' B B' H]
  unfold generalValue
  apply div_le_div_of_nonneg_right _ (by positivity)
  let l:=encodeLabel e
  have C:labelCount l 0+labelCount l 1+labelCount l 2+labelCount l 3=Fintype.card X:=by
    simpa only [Fin.sum_univ_four] using labelCount_sum l
  have U:=general_balanced_bound a b A A' B B' H (labelCount l 0) (labelCount l 1) (labelCount l 2) (labelCount l 3)
  rw [C] at U
  have T:labelCount l 0+labelCount l 1≤Fintype.card X:=by omega
  exact add_le_add_left (U.trans (maxGeneralScore_bound a b _ _ T)) _

theorem general_greedy_attained (a b:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1) (H:1≤a+b) :
    ∃ e:Fin 2→X→Fin 2,uniformScore (k:=2) (binaryChannel a b) (greedy (binaryChannel a b) e)=generalValue a b (Fintype.card X) := by
  let n:=Fintype.card X
  let t:ℕ:=(generalOptimalTotal a b n).val
  have HT:t≤n:=by have :=(generalOptimalTotal a b n).isLt;omega
  obtain ⟨u,v,w,z,C,T,E⟩:=general_balanced_attained a b n t HT
  obtain ⟨e,E0,E1,E2,E3⟩:=counts_realized (X:=X) u v w z C
  refine ⟨e,?_⟩
  rw [general_greedy_counts a b A A' B B' H,E0,E1,E2,E3,E]
  rfl

theorem general_bestValue (a b:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1) (H:1≤a+b) :
    bestValue (X:=X) (M:=Fin 2) (binaryChannel a b) 2=generalValue a b (Fintype.card X) := by
  apply le_antisymm
  · exact general_greedy_upper a b A A' B B' H (bestEncoder (binaryChannel a b) 2)
  · obtain ⟨e,E⟩:=general_greedy_attained (X:=X) a b A A' B B' H
    rw [←E]
    exact pure_noisy_upper (binaryChannel a b) (channel_nonneg a b A A' B B') (greedy (binaryChannel a b) e) 2 (by omega)

theorem actual_general_upper {S:Type} [Fintype S] (a b:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1) (H:1≤a+b)
    (p:S→StochasticProtocol X (Fin 2) (Fin 2) (Fin 2)) (w:S→ℝ)
    (WN:∀ s,0≤w s) (WS:∑ s,w s=1) (I:Nonempty (Incidence X 2)) (R:ℝ)
    (G:∀ i:Incidence X 2,R≤∑ s,w s*stochPay (binaryChannel a b) (p s) i.val.1 i.val.2) :
    R≤generalValue a b (Fintype.card X) := by
  rw [←general_bestValue (X:=X) a b A A' B B' H]
  exact shared_upper (binaryChannel a b) (channel_nonneg a b A A' B B') p w WN WS 2 (by omega) I R G

theorem actual_general_attained (a b:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1) (H:1≤a+b) :
    ∃ p:Equiv.Perm X→StochasticProtocol X (Fin 2) (Fin 2) (Fin 2),
      ∀ i:Incidence X 2,
        (∑ σ,stochPay (binaryChannel a b) (p σ) i.val.1 i.val.2)/(Fintype.card (Equiv.Perm X):ℝ)=
          generalValue a b (Fintype.card X) := by
  rw [←general_bestValue (X:=X) a b A A' B B' H]
  exact stochastic_attained (binaryChannel a b) 2

#print axioms general_bestValue
#print axioms actual_general_upper
#print axioms actual_general_attained
#print axioms general_greedy_counts
#print axioms general_greedy_upper
#print axioms general_greedy_attained
end
end DecisionNoisyFeedback
