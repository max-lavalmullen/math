import MathProofs.OrderValueSureFallback.FallbackLaws
namespace Fallback
open OrderValue ManySure Finset
noncomputable section

theorem avg_empty {ι : Type*} [DecidableEq ι] (f : List ι→ℝ) : avg ∅ f=f [] := by
  simp [avg,ps]

theorem avg_one {ι : Type*} [DecidableEq ι] (a : ι) (f : List ι→ℝ) :
    avg {a} f=f [a] := by
  have H:=avg_first_mul ({a}:Finset ι) f
  simpa [avg_empty] using H

theorem avg_two {ι : Type*} [DecidableEq ι] (a b : ι) (hab:a≠b) (f : List ι→ℝ) :
    avg {a,b} f=(f [a,b]+f [b,a])/2 := by
  have H:=avg_first_mul ({a,b}:Finset ι) f
  have e1 : ({a,b}:Finset ι).erase a={b}:=by ext i;simp [hab,Ne.symm hab] <;> aesop
  have e2 : ({a,b}:Finset ι).erase b={a}:=by ext i;simp [hab,Ne.symm hab] <;> aesop
  rw [card_insert_of_notMem (by simp [hab]),card_singleton,sum_insert (by simp [hab]),sum_singleton,e1,e2,avg_one,avg_one] at H
  norm_num at H
  linarith

theorem avg_three {ι : Type*} [DecidableEq ι] (a b c : ι) (hab:a≠b) (hac:a≠c) (hbc:b≠c) (f : List ι→ℝ) :
    avg {a,b,c} f=(f [a,b,c]+f [a,c,b]+f [b,a,c]+f [b,c,a]+f [c,a,b]+f [c,b,a])/6 := by
  have H:=avg_first_mul ({a,b,c}:Finset ι) f
  have e1 : ({a,b,c}:Finset ι).erase a={b,c}:=by ext i;simp [hab,hac,Ne.symm hab,Ne.symm hac] <;> aesop
  have e2 : ({a,b,c}:Finset ι).erase b={a,c}:=by ext i;simp [hab,hbc,Ne.symm hab,Ne.symm hbc] <;> aesop
  have e3 : ({a,b,c}:Finset ι).erase c={a,b}:=by ext i;simp [hac,hbc,Ne.symm hac,Ne.symm hbc] <;> aesop
  have N : a∉({b,c}:Finset ι):=by simp [hab,hac]
  have N2 : b∉({c}:Finset ι):=by simp [hbc]
  rw [card_insert_of_notMem N,card_insert_of_notMem N2,card_singleton,sum_insert N,sum_insert N2,sum_singleton,
    e1,e2,e3,avg_two b c hbc,avg_two a c hac,avg_two a b hab] at H
  norm_num at H
  linarith

theorem hidden_one {n : ℕ} (F : Fin n→ℝ→ℝ) (a : Fin n) :
    baseHidden F {a}=F a 1 := by
  have H:=baseHidden_mul F {a}
  simpa [baseHidden,hiddenSeeded] using H

theorem hidden_two {n : ℕ} (F : Fin n→ℝ→ℝ) (a b : Fin n) (hab:a≠b) :
    baseHidden F {a,b}=(F a (F b 1)+F b (F a 1))/2 := by
  have H:=baseHidden_mul F {a,b}
  have e1 : ({a,b}:Finset (Fin n)).erase a={b}:=by ext i;simp [hab,Ne.symm hab] <;> aesop
  have e2 : ({a,b}:Finset (Fin n)).erase b={a}:=by ext i;simp [hab,Ne.symm hab] <;> aesop
  rw [card_insert_of_notMem (by simp [hab]),card_singleton,sum_insert (by simp [hab]),sum_singleton,e1,e2,hidden_one,hidden_one] at H
  norm_num at H
  linarith

theorem hidden_three {n : ℕ} (F : Fin n→ℝ→ℝ) (a b c : Fin n) (hab:a≠b) (hac:a≠c) (hbc:b≠c) :
    baseHidden F {a,b,c}=(F a ((F b (F c 1)+F c (F b 1))/2)+F b ((F a (F c 1)+F c (F a 1))/2)+
      F c ((F a (F b 1)+F b (F a 1))/2))/3 := by
  have H:=baseHidden_mul F {a,b,c}
  have e1 : ({a,b,c}:Finset (Fin n)).erase a={b,c}:=by ext i;simp [hab,hac,Ne.symm hab,Ne.symm hac] <;> aesop
  have e2 : ({a,b,c}:Finset (Fin n)).erase b={a,c}:=by ext i;simp [hab,hbc,Ne.symm hab,Ne.symm hbc] <;> aesop
  have e3 : ({a,b,c}:Finset (Fin n)).erase c={a,b}:=by ext i;simp [hac,hbc,Ne.symm hac,Ne.symm hbc] <;> aesop
  have N : a∉({b,c}:Finset (Fin n)):=by simp [hab,hac]
  have N2 : b∉({c}:Finset (Fin n)):=by simp [hbc]
  rw [card_insert_of_notMem N,card_insert_of_notMem N2,card_singleton,sum_insert N,sum_insert N2,sum_singleton,
    e1,e2,e3,hidden_two F b c hbc,hidden_two F a c hac,hidden_two F a b hab] at H
  norm_num at H
  linarith

theorem revealed_three {n : ℕ} (F : Fin n→ℝ→ℝ) (a b c : Fin n) (hab:a≠b) (hac:a≠c) (hbc:b≠c) :
    baseRevealed F {a,b,c}=(F a (F b (F c 1))+F a (F c (F b 1))+F b (F a (F c 1))+
      F b (F c (F a 1))+F c (F a (F b 1))+F c (F b (F a 1)))/6 := by
  unfold baseRevealed
  rw [avg_three _ _ _ hab hac hbc]
  rfl

theorem small_equal {n : ℕ} (F : Fin n→ℝ→ℝ) (S : Finset (Fin n)) (h:S.card≤2) :
    baseHidden F S=baseRevealed F S := by
  have H:S.card=0∨S.card=1∨S.card=2:=by omega
  rcases H with h|h|h
  · have E:=card_eq_zero.mp h;subst S;simp [baseHidden,baseRevealed,hiddenSeeded,avg_empty,seeded]
  · obtain ⟨a,rfl⟩:=card_eq_one.mp h
    rw [hidden_one];simp [baseRevealed,avg_one,seeded]
  · obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp h
    rw [hidden_two F a b hab]
    simp [baseRevealed,avg_two a b hab,seeded]

theorem avg_revealed_eq {n : ℕ} (F : Fin n→ℝ→ℝ) :
    avg (Finset.univ : Finset (Fin n)) (revealedStage F)=revealedOrder F := by
  unfold avg revealedOrder ps
  rw [List.sum_toFinset _ (List.nodup_permutations _ (Finset.nodup_toList Finset.univ))]
  simp

#print axioms small_equal
#print axioms avg_revealed_eq
end
end Fallback
