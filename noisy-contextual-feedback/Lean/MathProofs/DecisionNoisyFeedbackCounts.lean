import MathProofs.DecisionNoisyFeedbackBinary
import MathProofs.DecisionNoisyFeedbackBSC
import MathProofs.DecisionNoisyFeedbackSymmetry
namespace DecisionNoisyFeedback
open Finset
open DecisionFeedback (Context Incidence incidence_card)
noncomputable section
variable {X:Type} [Fintype X] [DecidableEq X] [Nonempty X]

def labelCount (l:X→Fin 4) (j:Fin 4) : ℕ := (univ.filter fun x=>l x=j).card

theorem labelCount_sum (l:X→Fin 4) : (∑ j,labelCount l j)=Fintype.card X := by
  unfold labelCount
  simp_rw [card_filter]
  rw [sum_comm]
  simp

theorem group_count_sum (l:X→Fin 4) (f:Fin 4→ℝ) :
    (∑ x,f (l x)) = ∑ j,(labelCount l j:ℝ)*f j := by
  classical
  unfold labelCount
  calc
    _ = ∑ x:X,∑ j:Fin 4,if l x=j then f j else 0 := by
      apply sum_congr rfl;intro x _
      rw [sum_eq_single (l x)]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl;intro j _
      rw [←sum_filter,sum_const,nsmul_eq_mul]

theorem group_pair_sum (a:ℝ) (l:X→Fin 4) :
    (∑ x:X,∑ z:X,bscDist a (l x) (l z)) =
      ∑ i:Fin 4,∑ j:Fin 4,(labelCount l i:ℝ)*(labelCount l j:ℝ)*bscDist a i j := by
  calc
    _ = ∑ x:X,∑ j:Fin 4,(labelCount l j:ℝ)*bscDist a (l x) j := by
      apply sum_congr rfl;intro x _
      exact group_count_sum l (fun j=>bscDist a (l x) j)
    _ = _ := by
      rw [group_count_sum l (fun i=>∑ j:Fin 4,(labelCount l j:ℝ)*bscDist a i j)]
      simp_rw [mul_sum,mul_assoc]

theorem ordered_dist_score (a:ℝ) (A:1/2≤a) (B:a≤1) (l:X→Fin 4) :
    (∑ x:X,∑ z:X,bscDist a (l x) (l z)) =
    2*bscScore a (labelCount l 0) (labelCount l 1) (labelCount l 2) (labelCount l 3) := by
  rw [group_pair_sum]
  simp only [Fin.sum_univ_four,bscDist_diag,bscDist_01,bscDist_02 a A B,bscDist_03 a A B,
    bscDist_12 a A B,bscDist_13 a A B,bscDist_23 a A,
    show bscDist a 1 0=1 by rw [bscDist_sym,bscDist_01],
    show bscDist a 2 0=a by rw [bscDist_sym,bscDist_02 a A B],
    show bscDist a 3 0=a by rw [bscDist_sym,bscDist_03 a A B],
    show bscDist a 2 1=a by rw [bscDist_sym,bscDist_12 a A B],
    show bscDist a 3 1=a by rw [bscDist_sym,bscDist_13 a A B],
    show bscDist a 3 2=2*a-1 by rw [bscDist_sym,bscDist_23 a A]]
  unfold bscScore
  ring

abbrev OrderedPair (X:Type) := {p:X×X // p.1≠p.2}

def pairInc (p:OrderedPair X) : Incidence X 2 :=
  ⟨({p.val.1,p.val.2},p.val.1),by
    constructor
    · simp [p.prop]
    · simp⟩

def pairEquiv : OrderedPair X ≃ Incidence X 2 := Equiv.ofBijective pairInc (by
  constructor
  · intro p q h
    have E:=congrArg Subtype.val h
    have h1: p.val.1=q.val.1:=congrArg Prod.snd E
    have H:({p.val.1,p.val.2}:Finset X)={q.val.1,q.val.2}:=congrArg Prod.fst E
    have hp:p.val.2∈({q.val.1,q.val.2}:Finset X):=by rw [←H];simp
    simp only [mem_insert,mem_singleton] at hp
    have h2:p.val.2=q.val.2:=hp.resolve_left (by rw [←h1];exact Ne.symm p.prop)
    exact Subtype.ext (Prod.ext h1 h2)
  · intro i
    obtain ⟨x,z,hxz,hH⟩:=card_eq_two.mp i.prop.1
    have hx:i.val.2=x ∨ i.val.2=z:=by
      have := i.prop.2;rw [hH] at this;simpa using this
    rcases hx with hx|hx
    · refine ⟨⟨(x,z),hxz⟩,Subtype.ext (Prod.ext hH.symm hx.symm)⟩
    · refine ⟨⟨(z,x),Ne.symm hxz⟩,Subtype.ext (Prod.ext ?_ hx.symm)⟩
      change ({z,x}:Finset X)=i.val.1
      rw [hH,pair_comm])

theorem context_count_sum (a:ℝ) (A:1/2≤a) (B:a≤1) (e:Fin 2→X→Fin 2) :
  (∑ H:Context X 2,branchScore (bsc a) e H.val (bestFeedback (bsc a) e H.val)) =
    (Nat.choose (Fintype.card X) 2:ℝ)+
      bscScore a (labelCount (encodeLabel e) 0) (labelCount (encodeLabel e) 1)
      (labelCount (encodeLabel e) 2) (labelCount (encodeLabel e) 3) := by
  let l:=encodeLabel e
  let g:Finset X→ℝ:=fun H=>branchScore (bsc a) e H (bestFeedback (bsc a) e H)
  have S : (∑ i:Incidence X 2,g i.val.1) = 2*∑ H:Context X 2,g H.val := by
    rw [←Equiv.sum_comp (DecisionFeedback.incEquivSigma (X:=X) 2).symm (fun i:Incidence X 2=>g i.val.1),Fintype.sum_sigma,mul_sum]
    apply sum_congr rfl;intro H _
    change (∑ x:{x // x∈H.val},g H.val)=2*g H.val
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,H.prop]
    norm_num
  have P : (∑ i:Incidence X 2,g i.val.1) =
      ∑ p:OrderedPair X,(1+bscDist a (l p.val.1) (l p.val.2)) := by
    rw [←Equiv.sum_comp (pairEquiv (X:=X)) (fun i:Incidence X 2=>g i.val.1)]
    apply sum_congr rfl;intro p _
    exact binary_pair_best a (by linarith) B e p.val.1 p.val.2
  have D : (∑ p:OrderedPair X,bscDist a (l p.val.1) (l p.val.2)) =
      ∑ x:X,∑ z:X,bscDist a (l x) (l z) := by
    rw [←sum_subtype (p:=fun p:X×X=>p.1≠p.2) (univ.filter fun p:X×X=>p.1≠p.2) (fun p=>by simp) (fun p=>bscDist a (l p.1) (l p.2))]
    rw [sum_filter,Fintype.sum_prod_type]
    apply sum_congr rfl;intro x _
    apply sum_congr rfl;intro z _
    by_cases h:x=z <;> simp [h,bscDist_diag]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,D,ordered_dist_score a A B l] at P
  have C:=Fintype.card_congr (pairEquiv (X:=X))
  rw [incidence_card] at C
  rw [card_univ,C,Nat.cast_mul] at P
  norm_num at P
  change (∑ H:Context X 2,g H.val)=_
  linarith

#print axioms group_pair_sum
#print axioms ordered_dist_score
#print axioms context_count_sum
end
end DecisionNoisyFeedback
