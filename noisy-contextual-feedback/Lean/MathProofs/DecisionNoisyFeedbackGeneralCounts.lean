import MathProofs.DecisionNoisyFeedbackAsymmetric
import MathProofs.DecisionNoisyFeedbackCounts
namespace DecisionNoisyFeedback
open Finset
open DecisionFeedback (Context Incidence incidence_card)
noncomputable section
variable {X:Type} [Fintype X] [DecidableEq X] [Nonempty X]
def generalScore (a b u v w z:ℝ) : ℝ :=
  u*v+mixedDist a b*w*z+a*(u*w+v*z)+b*(u*z+v*w)
theorem general_group_pair_sum (a b:ℝ) (l:X→Fin 4) :
    (∑ x:X,∑ z:X,generalDist a b (l x) (l z)) =
      ∑ i:Fin 4,∑ j:Fin 4,(labelCount l i:ℝ)*(labelCount l j:ℝ)*generalDist a b i j := by
  calc
    _ = ∑ x:X,∑ j:Fin 4,(labelCount l j:ℝ)*generalDist a b (l x) j := by
      apply sum_congr rfl;intro x _
      exact group_count_sum l (fun j=>generalDist a b (l x) j)
    _ = _ := by
      rw [group_count_sum l (fun i=>∑ j:Fin 4,(labelCount l j:ℝ)*generalDist a b i j)]
      simp_rw [mul_sum,mul_assoc]

theorem general_ordered_dist_score (a b:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1) (H:1≤a+b) (l:X→Fin 4) :
    (∑ x:X,∑ z:X,generalDist a b (l x) (l z)) =
    2*generalScore a b (labelCount l 0) (labelCount l 1) (labelCount l 2) (labelCount l 3) := by
  rw [general_group_pair_sum]
  simp only [Fin.sum_univ_four,generalDist_diag,generalDist_01,generalDist_02 a b A B' H,generalDist_03 a b A' B H,
    generalDist_12 a b A' B H,generalDist_13 a b A B' H,generalDist_23 a b H,
    show generalDist a b 1 0=1 by rw [generalDist_sym,generalDist_01],
    show generalDist a b 2 0=a by rw [generalDist_sym,generalDist_02 a b A B' H],
    show generalDist a b 3 0=b by rw [generalDist_sym,generalDist_03 a b A' B H],
    show generalDist a b 2 1=b by rw [generalDist_sym,generalDist_12 a b A' B H],
    show generalDist a b 3 1=a by rw [generalDist_sym,generalDist_13 a b A B' H],
    show generalDist a b 3 2=mixedDist a b by rw [generalDist_sym,generalDist_23 a b H]]
  unfold generalScore
  ring

theorem general_context_count_sum (a b:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1) (H:1≤a+b) (e:Fin 2→X→Fin 2) :
  (∑ H:Context X 2,branchScore (binaryChannel a b) e H.val (bestFeedback (binaryChannel a b) e H.val)) =
    (Nat.choose (Fintype.card X) 2:ℝ)+
      generalScore a b (labelCount (encodeLabel e) 0) (labelCount (encodeLabel e) 1)
      (labelCount (encodeLabel e) 2) (labelCount (encodeLabel e) 3) := by
  let l:=encodeLabel e
  let g:Finset X→ℝ:=fun H=>branchScore (binaryChannel a b) e H (bestFeedback (binaryChannel a b) e H)
  have S : (∑ i:Incidence X 2,g i.val.1) = 2*∑ H:Context X 2,g H.val := by
    rw [←Equiv.sum_comp (DecisionFeedback.incEquivSigma (X:=X) 2).symm (fun i:Incidence X 2=>g i.val.1),Fintype.sum_sigma,mul_sum]
    apply sum_congr rfl;intro H _
    change (∑ x:{x // x∈H.val},g H.val)=2*g H.val
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,H.prop]
    norm_num
  have P : (∑ i:Incidence X 2,g i.val.1) =
      ∑ p:OrderedPair X,(1+generalDist a b (l p.val.1) (l p.val.2)) := by
    rw [←Equiv.sum_comp (pairEquiv (X:=X)) (fun i:Incidence X 2=>g i.val.1)]
    apply sum_congr rfl;intro p _
    exact general_pair_best a b A A' B B' e p.val.1 p.val.2
  have D : (∑ p:OrderedPair X,generalDist a b (l p.val.1) (l p.val.2)) =
      ∑ x:X,∑ z:X,generalDist a b (l x) (l z) := by
    rw [←sum_subtype (p:=fun p:X×X=>p.1≠p.2) (univ.filter fun p:X×X=>p.1≠p.2) (fun p=>by simp) (fun p=>generalDist a b (l p.1) (l p.2))]
    rw [sum_filter,Fintype.sum_prod_type]
    apply sum_congr rfl;intro x _
    apply sum_congr rfl;intro z _
    by_cases h:x=z <;> simp [h,generalDist_diag]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,D,general_ordered_dist_score a b A A' B B' H l] at P
  have C:=Fintype.card_congr (pairEquiv (X:=X))
  rw [incidence_card] at C
  rw [card_univ,C,Nat.cast_mul] at P
  norm_num at P
  change (∑ H:Context X 2,g H.val)=_
  linarith


#print axioms general_group_pair_sum
#print axioms general_ordered_dist_score
#print axioms general_context_count_sum
end
end DecisionNoisyFeedback
