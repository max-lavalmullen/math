import MathProofs.CorrelationGapTwoSureAffineTaggedHidden
namespace MathProofs.TwoSureAffineEnvelope
open Finset
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

theorem affine_known (a:ι→ℝ)(q:Bool→ℝ)
    (K:Finset (Tag ι)→(ℝ→ℝ)→ℝ)(K0:∀f,K ∅ f=f 0)
    (KR:∀L f,(L.card:ℝ)*K L f=∑i∈L,K (L.erase i) (fun x=>f (taggedRef a q i x))):
    ∀S f,K (affSet S) f=f (total a S):=by
  intro S
  induction S using Finset.strongInductionOn
  · rename_i S ih
    intro f
    by_cases E:S=∅
    · subst S;simpa [affSet,total] using K0 f
    · have C:(0:ℝ)<S.card:=by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr E)
      have V:=KR (affSet S) f
      rw [aff_card] at V
      have W:(∑j∈affSet S,K ((affSet S).erase j) (fun x=>f (taggedRef a q j x)))=
           (S.card:ℝ)*f (total a S):=by
        unfold affSet
        rw [sum_map]
        calc
          _=∑i∈S,f (total a S):=by
            apply sum_congr rfl
            intro i hi
            change K ((affSet S).erase (Sum.inl i)) (fun x=>f (a i+x))=f (total a S)
            rw [aff_erase,ih (S.erase i) (erase_ssubset hi),total_erase S a i hi]
            congr 1
            ring
          _=_:=by simp [nsmul_eq_mul]
      rw [W] at V
      exact mul_left_cancel₀ (ne_of_gt C) V

theorem known_shift (F:Tag ι→ℝ→ℝ)(K:Finset (Tag ι)→(ℝ→ℝ)→ℝ)
    (K0:∀f,K ∅ f=f 0)
    (KR:∀L f,(L.card:ℝ)*K L f=∑i∈L,K (L.erase i) (fun x=>f (F i x))):
    ∀L c f,K L (fun x=>c+f x)=c+K L f:=by
  intro L
  induction L using Finset.strongInductionOn
  · rename_i L ih
    intro c f
    by_cases E:L=∅
    · subst L;simp [K0]
    · have C:(0:ℝ)<L.card:=by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr E)
      have V:=KR L (fun x=>c+f x)
      have W:=KR L f
      have X:(∑i∈L,K (L.erase i) (fun x=>c+f (F i x)))=
          (L.card:ℝ)*c+∑i∈L,K (L.erase i) (fun x=>f (F i x)):=by
        calc
          _=∑i∈L,(c+K (L.erase i) (fun x=>f (F i x))):=by
            apply sum_congr rfl
            intro i hi
            exact ih (L.erase i) (erase_ssubset hi) c (fun x=>f (F i x))
          _=_:=by rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      rw [X,←W] at V
      apply mul_left_cancel₀ (ne_of_gt C)
      linarith only [V]

theorem one_known_tag_rec (a:ι→ℝ)(q:Bool→ℝ)
    (K:Finset (Tag ι)→(ℝ→ℝ)→ℝ)(K0:∀f,K ∅ f=f 0)
    (KR:∀L f,(L.card:ℝ)*K L f=∑i∈L,K (L.erase i) (fun x=>f (taggedRef a q i x)))
    (S:Finset ι)(b:Bool)(c:ℝ)(f:ℝ→ℝ):
    ((S.card:ℝ)+1)*K (oneSet S b) (fun x=>f (c+x))=
      f (c+max (q b) (total a S))+∑i∈S,K (oneSet (S.erase i) b) (fun x=>f (c+a i+x)):=by
  have E:=KR (oneSet S b) (fun x=>f (c+x))
  rw [one_card,Nat.cast_add,Nat.cast_one] at E
  conv at E => rhs; rw [oneSet,sum_insert (inr_not_aff S b)]
  change ((S.card:ℝ)+1)*K (oneSet S b) (fun x=>f (c+x))=
    K ((oneSet S b).erase (Sum.inr b)) (fun x=>f (c+max (q b) x))+
    ∑j∈affSet S,K ((oneSet S b).erase j) (fun x=>f (c+taggedRef a q j x)) at E
  rw [one_erase_sure,affine_known a q K K0 KR] at E
  rw [E]
  congr 1
  unfold affSet
  rw [sum_map]
  apply sum_congr rfl
  intro i hi
  change K ((oneSet S b).erase (Sum.inl i)) (fun x=>f (c+(a i+x)))=_
  rw [one_erase_aff]
  congr 1
  funext x
  congr 1
  ring

theorem one_known_tag_value (a:ι→ℝ)(q:Bool→ℝ)
    (K:Finset (Tag ι)→(ℝ→ℝ)→ℝ)(K0:∀f,K ∅ f=f 0)
    (KR:∀L f,(L.card:ℝ)*K L f=∑i∈L,K (L.erase i) (fun x=>f (taggedRef a q i x)))
    (b:Bool)(f:ℝ→ℝ):
    ∀S c,K (oneSet S b) (fun x=>f (c+x))=oneKnown S a (q b) c f:=by
  apply oneKnown_unique a (q b) f
  intro S c
  exact one_known_tag_rec a q K K0 KR S b c f

theorem two_known_tag_rec (a:ι→ℝ)(q:Bool→ℝ)
    (K:Finset (Tag ι)→(ℝ→ℝ)→ℝ)(K0:∀f,K ∅ f=f 0)
    (KR:∀L f,(L.card:ℝ)*K L f=∑i∈L,K (L.erase i) (fun x=>f (taggedRef a q i x)))
    (S:Finset ι):
    ((S.card:ℝ)+2)*K (twoSet S) id=
      revealedOuter S a (q false) (q true)+revealedOuter S a (q true) (q false)+
      ∑i∈S,(a i+K (twoSet (S.erase i)) id):=by
  have E:=KR (twoSet S) id
  rw [two_card,Nat.cast_add,Nat.cast_ofNat,sum_two_tags] at E
  change ((S.card:ℝ)+2)*K (twoSet S) id=
      K ((twoSet S).erase (Sum.inr false)) (fun x=>max (q false) x)+
      K ((twoSet S).erase (Sum.inr true)) (fun x=>max (q true) x)+
      ∑i∈S,K ((twoSet S).erase (Sum.inl i)) (fun x=>a i+x) at E
  rw [two_erase_false,two_erase_true] at E
  have F (b c:Bool):K (oneSet S b) (fun x=>max (q c) x)=revealedOuter S a (q c) (q b):=by
    have X:=one_known_tag_value a q K K0 KR b (fun x=>max (q c) x) S 0
    rw [oneKnown_revealedOuter] at X
    simpa using X
  rw [F,F] at E
  simp_rw [two_erase_aff] at E
  have J:(∑i∈S,K (twoSet (S.erase i)) (fun x=>a i+x))=
      ∑i∈S,(a i+K (twoSet (S.erase i)) id):=by
    apply sum_congr rfl
    intro i hi
    exact known_shift (taggedRef a q) K K0 KR (twoSet (S.erase i)) (a i) id
  rwa [J] at E

theorem two_known_tag_value (a:ι→ℝ)(q:Bool→ℝ)
    (K:Finset (Tag ι)→(ℝ→ℝ)→ℝ)(K0:∀f,K ∅ f=f 0)
    (KR:∀L f,(L.card:ℝ)*K L f=∑i∈L,K (L.erase i) (fun x=>f (taggedRef a q i x))):
    ∀S,K (twoSet S) id=subsetRevealed S a (q false) (q true):=by
  apply recurrence_unique 1 (fun S=>K (twoSet S) id)
    (fun S=>subsetRevealed S a (q false) (q true)) a
    (fun S=>revealedOuter S a (q false) (q true)+revealedOuter S a (q true) (q false))
  · intro S;simpa [add_assoc,show (1:ℝ)+1=2 by norm_num] using two_known_tag_rec a q K K0 KR S
  · intro S;simpa [add_assoc,show (1:ℝ)+1=2 by norm_num] using subsetRevealed_rec S a (q false) (q true)

#print axioms affine_known
#print axioms known_shift
#print axioms one_known_tag_value
#print axioms two_known_tag_value
end
end MathProofs.TwoSureAffineEnvelope
