import MathProofs.DecisionNoisyFeedbackCounts
namespace DecisionNoisyFeedback
open Finset
noncomputable section
variable {X:Type} [Fintype X] [DecidableEq X] [Nonempty X]

def labelEncoder (l:X→Fin 4) (y:Fin 2) (x:X) : Fin 2 :=
  if l x=0 then 0 else if l x=1 then 1 else if l x=2 then
    if y=0 then 1 else 0 else if y=0 then 0 else 1

theorem encode_label_inverse (l:X→Fin 4) (x:X) : encodeLabel (labelEncoder l) x=l x := by
  unfold encodeLabel labelEncoder
  have H: l x=0 ∨ l x=1 ∨ l x=2 ∨ l x=3:=by omega
  rcases H with H|H|H|H <;> norm_num [H,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
    show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]

def realizeLabels (c:Fin 4→ℕ) (HC:∑ i,c i=Fintype.card X) : X→Fin 4 :=
  fun x=>(Fintype.equivOfCardEq (β:=Σ i:Fin 4,Fin (c i)) (by simp [Fintype.card_sigma,HC]) x).1

theorem realize_label_count (c:Fin 4→ℕ) (HC:∑ i,c i=Fintype.card X) (j:Fin 4) :
    labelCount (realizeLabels (X:=X) c HC) j=c j := by
  classical
  let f:X≃Σ i:Fin 4,Fin (c i):=Fintype.equivOfCardEq (by simp [Fintype.card_sigma,HC])
  let l:X→Fin 4:=realizeLabels c HC
  let g₁ : {x:X // l x=j} ≃ {s:Σ i:Fin 4,Fin (c i) // s.1=j} :=
    Equiv.subtypeEquiv f (fun _=>Iff.rfl)
  let g₂ : {s:Σ i:Fin 4,Fin (c i) // s.1=j} ≃ Fin (c j) := {
    toFun := fun s=>Fin.cast (congrArg c s.prop) s.val.2
    invFun := fun q=>⟨⟨j,q⟩,rfl⟩
    left_inv := by
      rintro ⟨⟨i,q⟩,h⟩
      dsimp at h
      subst i
      rfl
    right_inv := by intro q;rfl
  }
  let g:=g₁.trans g₂
  have R:=Fintype.card_congr g
  rw [Fintype.card_fin,Fintype.card_of_subtype (univ.filter fun x=>l x=j) (fun x=>by simp)] at R
  exact R

theorem counts_realized (u v w z:ℕ) (H:u+v+w+z=Fintype.card X) :
    ∃ e:Fin 2→X→Fin 2,
      labelCount (encodeLabel e) 0=u ∧ labelCount (encodeLabel e) 1=v ∧
      labelCount (encodeLabel e) 2=w ∧ labelCount (encodeLabel e) 3=z := by
  let c:Fin 4→ℕ:=![u,v,w,z]
  have C:∑ i,c i=Fintype.card X:=by simpa [c,Fin.sum_univ_four] using H
  let l:X→Fin 4:=realizeLabels c C
  refine ⟨labelEncoder l,?_⟩
  have F:encodeLabel (labelEncoder l)=l:=funext (encode_label_inverse l)
  rw [F]
  exact ⟨realize_label_count c C 0,realize_label_count c C 1,realize_label_count c C 2,realize_label_count c C 3⟩

#print axioms encode_label_inverse
#print axioms realize_label_count
#print axioms counts_realized
end
end DecisionNoisyFeedback
