import MathProofs.CorrelationGapTwoSureAffineActualRetention
import MathProofs.CorrelationGapTwoSureAffineSpikePositive
namespace MathProofs.TwoSureAffineEnvelope
open Finset
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

abbrev Tag (ι:Type*) := Sum ι Bool
def leftEmb : ι ↪ Tag ι := ⟨Sum.inl,Sum.inl_injective⟩
def affSet (S:Finset ι):Finset (Tag ι):=S.map leftEmb
def oneSet (S:Finset ι)(b:Bool):Finset (Tag ι):=insert (Sum.inr b) (affSet S)
def twoSet (S:Finset ι):Finset (Tag ι):=insert (Sum.inr false) (oneSet S true)

theorem inr_not_aff (S:Finset ι)(b:Bool):Sum.inr b∉affSet S:=by
  simp [affSet,leftEmb]
theorem false_not_one (S:Finset ι):Sum.inr false∉oneSet S true:=by
  simp [oneSet,inr_not_aff]
theorem aff_card (S:Finset ι):(affSet S).card=S.card:=by simp [affSet]
theorem one_card (S:Finset ι)(b:Bool):(oneSet S b).card=S.card+1:=by
  rw [oneSet,card_insert_of_notMem (inr_not_aff S b),aff_card]
theorem two_card (S:Finset ι):(twoSet S).card=S.card+2:=by
  rw [twoSet,card_insert_of_notMem (false_not_one S),one_card]

theorem aff_erase (S:Finset ι)(i:ι):(affSet S).erase (Sum.inl i)=affSet (S.erase i):=by
  ext j
  cases j with
  | inl j=>simp [affSet,leftEmb,Finset.mem_erase,ne_comm]
  | inr b=>simp [inr_not_aff]
theorem one_erase_aff (S:Finset ι)(b:Bool)(i:ι):(oneSet S b).erase (Sum.inl i)=oneSet (S.erase i) b:=by
  ext j
  cases j with
  | inl j=>simp [oneSet,affSet,leftEmb,Finset.mem_erase,ne_comm]
  | inr c=>simp [oneSet,inr_not_aff]
theorem two_erase_aff (S:Finset ι)(i:ι):(twoSet S).erase (Sum.inl i)=twoSet (S.erase i):=by
  ext j
  cases j with
  | inl j=>simp [twoSet,oneSet,affSet,leftEmb,Finset.mem_erase,ne_comm]
  | inr b=>simp [twoSet,oneSet,inr_not_aff]
theorem one_erase_sure (S:Finset ι)(b:Bool):(oneSet S b).erase (Sum.inr b)=affSet S:=by
  simp [oneSet,inr_not_aff]
theorem two_erase_false (S:Finset ι):(twoSet S).erase (Sum.inr false)=oneSet S true:=by
  simp [twoSet,false_not_one]
theorem two_erase_true (S:Finset ι):(twoSet S).erase (Sum.inr true)=oneSet S false:=by
  ext j
  cases j with
  | inl i=>simp [twoSet,oneSet,affSet,leftEmb]
  | inr b=>cases b <;> simp [twoSet,oneSet,inr_not_aff]

def taggedRef (a:ι→ℝ)(q:Bool→ℝ):Tag ι→ℝ→ℝ
  | Sum.inl i,t=>a i+t
  | Sum.inr b,t=>max (q b) t

theorem affine_hidden (a:ι→ℝ)(q:Bool→ℝ)(H:Finset (Tag ι)→ℝ)(H0:H ∅=0)
   (HR:∀L,(L.card:ℝ)*H L=∑i∈L,taggedRef a q i (H (L.erase i))):
    ∀S,H (affSet S)=total a S:=by
  intro S
  induction S using Finset.strongInductionOn
  · rename_i S ih
    by_cases E:S=∅
    · subst S;simpa [affSet,total] using H0
    · have C:(0:ℝ)<S.card:=by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr E)
      have V:=HR (affSet S)
      rw [aff_card] at V
      have W:(∑j∈affSet S,taggedRef a q j (H ((affSet S).erase j)))=
          (S.card:ℝ)*total a S:=by
        unfold affSet
        rw [sum_map]
        calc
          _=∑i∈S,total a S:=by
            apply sum_congr rfl
            intro i hi
            change a i+H ((affSet S).erase (Sum.inl i))=total a S
            rw [aff_erase,ih (S.erase i) (erase_ssubset hi),total_erase S a i hi]
            ring
          _=_:=by simp [nsmul_eq_mul]
      rw [W] at V
      exact mul_left_cancel₀ (ne_of_gt C) V

theorem one_hidden_rec (a:ι→ℝ)(q:Bool→ℝ)(H:Finset (Tag ι)→ℝ)(H0:H ∅=0)
   (HR:∀L,(L.card:ℝ)*H L=∑i∈L,taggedRef a q i (H (L.erase i)))
   (S:Finset ι)(b:Bool):
    ((S.card:ℝ)+1)*H (oneSet S b)=max (q b) (total a S)+∑i∈S,(a i+H (oneSet (S.erase i) b)):=by
  have E:=HR (oneSet S b)
  rw [one_card,Nat.cast_add,Nat.cast_one] at E
  conv at E => rhs; rw [oneSet,sum_insert (inr_not_aff S b)]
  change ((S.card:ℝ)+1)*H (oneSet S b)=max (q b) (H ((oneSet S b).erase (Sum.inr b)))+
    ∑j∈affSet S,taggedRef a q j (H ((oneSet S b).erase j)) at E
  rw [one_erase_sure,affine_hidden a q H H0 HR] at E
  rw [E]
  congr 1
  unfold affSet
  rw [sum_map]
  apply sum_congr rfl
  intro i hi
  change a i+H ((oneSet S b).erase (Sum.inl i))=_
  rw [one_erase_aff]

theorem one_hidden_value (a:ι→ℝ)(q:Bool→ℝ)(H:Finset (Tag ι)→ℝ)(H0:H ∅=0)
   (HR:∀L,(L.card:ℝ)*H L=∑i∈L,taggedRef a q i (H (L.erase i))) (b:Bool):
    ∀S,H (oneSet S b)=oneValue S a (q b):=by
  apply recurrence_unique 0 (fun S=>H (oneSet S b)) (fun S=>oneValue S a (q b)) a (fun S=>max (q b) (total a S))
  · intro S;simpa using one_hidden_rec a q H H0 HR S b
  · intro S;simpa using oneValue_rec S a (q b)

theorem sum_two_tags (S:Finset ι)(f:Tag ι→ℝ):
    ∑j∈twoSet S,f j=f (Sum.inr false)+f (Sum.inr true)+∑i∈S,f (Sum.inl i):=by
  rw [twoSet,sum_insert (false_not_one S),oneSet,sum_insert (inr_not_aff S true),affSet,sum_map]
  simp [leftEmb,add_assoc]

theorem two_hidden_rec (a:ι→ℝ)(q:Bool→ℝ)(H:Finset (Tag ι)→ℝ)(H0:H ∅=0)
   (HR:∀L,(L.card:ℝ)*H L=∑i∈L,taggedRef a q i (H (L.erase i)))
   (S:Finset ι):
    ((S.card:ℝ)+2)*H (twoSet S)=max (q false) (oneValue S a (q true))+
      max (q true) (oneValue S a (q false))+∑i∈S,(a i+H (twoSet (S.erase i))):=by
  have E:=HR (twoSet S)
  rw [two_card,Nat.cast_add,Nat.cast_ofNat,sum_two_tags] at E
  change ((S.card:ℝ)+2)*H (twoSet S)=
      max (q false) (H ((twoSet S).erase (Sum.inr false)))+
      max (q true) (H ((twoSet S).erase (Sum.inr true)))+
      ∑i∈S,(a i+H ((twoSet S).erase (Sum.inl i))) at E
  simp_rw [two_erase_false,two_erase_true,one_hidden_value a q H H0 HR,two_erase_aff] at E
  exact E

theorem two_hidden_value (a:ι→ℝ)(q:Bool→ℝ)(H:Finset (Tag ι)→ℝ)(H0:H ∅=0)
   (HR:∀L,(L.card:ℝ)*H L=∑i∈L,taggedRef a q i (H (L.erase i))):
    ∀S,H (twoSet S)=subsetHidden S a (q false) (q true):=by
  apply recurrence_unique 1 (fun S=>H (twoSet S))
    (fun S=>subsetHidden S a (q false) (q true)) a
    (fun S=>max (q false) (oneValue S a (q true))+max (q true) (oneValue S a (q false)))
  · intro S;simpa [add_assoc,show (1:ℝ)+1=2 by norm_num] using two_hidden_rec a q H H0 HR S
  · intro S;simpa [add_assoc,show (1:ℝ)+1=2 by norm_num] using subsetHidden_rec S a (q false) (q true)

#print axioms two_hidden_value
#print axioms affine_hidden
#print axioms one_hidden_rec
#print axioms one_hidden_value
end
end MathProofs.TwoSureAffineEnvelope
