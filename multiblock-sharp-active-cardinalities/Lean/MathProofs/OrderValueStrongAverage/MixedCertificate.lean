import MathProofs.OrderValueStrongAverage.MultiData
import MathProofs.OrderValueStrongAverage.StrictCertificate
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

abbrev MixedRow (m t:ℕ):=ExtRow m ⊕ Fin t
def mixedCoeff {m t:ℕ}(p q:Fin t→Fin m→ℚ)(r:MixedRow m t)(k:Coord m):ℚ:=
  match r with
  | .inl r=>extCoeff r k
  | .inr j=>extraCoeff (p j) (q j) k

def mixedValid {m t:ℕ}(r:MixedRow m t):Prop:=
  match r with
  | .inl r=>extValid r
  | .inr _=>True

def mixedVector {m t:ℕ}(p q:Fin t→Fin m→ℚ)(xs:List (MixedRow m t×ℚ))(k:Coord m):ℚ:=
  match xs with
  | []=>0
  | r::rs=>r.2*mixedCoeff p q r.1 k+mixedVector p q rs k

def mixedCertValid {m t:ℕ}(xs:List (MixedRow m t×ℚ)):Prop:=
  ∀ r∈xs,mixedValid r.1 ∧ 0≤r.2

theorem mixed_valid_nil {m t:ℕ}:mixedCertValid ([] : List (MixedRow m t×ℚ)):=by simp [mixedCertValid]
theorem mixed_valid_cons {m t:ℕ}{r:MixedRow m t×ℚ}{rs:List (MixedRow m t×ℚ)}
    (hp:mixedValid r.1 ∧ 0≤r.2)(hs:mixedCertValid rs):mixedCertValid (r::rs):=by
  intro q hq
  rcases List.mem_cons.mp hq with h|h
  · simpa [h] using hp
  · exact hs q h

theorem mixed_model_rows {m t:ℕ}(hm:0<m){F:ℝ→ℝ}{c:Fin m→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin m)),(c i:ℝ)≤B)
    (act:∀ i:Fin m,B≤F (c i))(sorted:Antitone c)
    (p q:Fin t→Fin m→ℚ)
    (cut:∀ j,(∑ r∈range m,subsetAvg univ (r+1) (subsetG M))≤
      (∑ i:Fin m,(p j i:ℝ)*deficit F B (c i))+
      (∑ i:Fin m,(q j i:ℝ)*surplus F B (c i)))
    (r:MixedRow m t)(valid:mixedValid r):
    dot (mixedCoeff p q r) (value B (F B) (F 0) (fun i=>deficit F B (c i)) (fun i=>surplus F B (c i))
      (fun i=>subsetAvg univ (i.val+1) (subsetG M)))≤0:=by
  rcases r with r|j
  · exact ext_model_rows hm M hF muB bounds act sorted r valid
  · change dot (extraCoeff (p j) (q j)) _≤0
    rw [extra_eval]
    have K:=cut j
    rw [←Fin.sum_univ_eq_sum_range] at K
    linarith only [K]

theorem mixed_dot_bound {m t:ℕ}(p q:Fin t→Fin m→ℚ)(xs:List (MixedRow m t×ℚ))(v:Coord m→ℝ)
    (hv:mixedCertValid xs)(hrow:∀ r:MixedRow m t,mixedValid r → dot (mixedCoeff p q r) v≤0):
    dot (mixedVector p q xs) v≤0:=by
  induction xs with
  | nil=>simp [mixedVector,dot]
  | cons a ps ih=>
    have h:=hv a (by simp)
    have ht:mixedCertValid ps:=fun q hq=>hv q (List.mem_cons_of_mem a hq)
    change dot (fun k=>a.2*mixedCoeff p q a.1 k+mixedVector p q ps k) _≤0
    rw [dot_add,dot_smul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast h.2) (hrow _ h.1)) (ih ht)

theorem mixed_dot_strict {m t:ℕ}(p q:Fin t→Fin m→ℚ)(xs:List (MixedRow m t×ℚ))(v:Coord m→ℝ)
    (hv:mixedCertValid xs)(hrow:∀ r:MixedRow m t,mixedValid r → dot (mixedCoeff p q r) v≤0)
    (witness:∃ a∈xs,0<a.2 ∧ dot (mixedCoeff p q a.1) v<0):
    dot (mixedVector p q xs) v<0:=by
  induction xs with
  | nil=>simp at witness
  | cons a ps ih=>
    have h:=hv a (by simp)
    have ht:mixedCertValid ps:=fun q hq=>hv q (List.mem_cons_of_mem a hq)
    change dot (fun k=>a.2*mixedCoeff p q a.1 k+mixedVector p q ps k) _<0
    rw [dot_add,dot_smul]
    obtain ⟨z,hq,qp,qs⟩:=witness
    rcases List.mem_cons.mp hq with rfl|hq
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by exact_mod_cast qp) qs) (mixed_dot_bound p q ps v ht hrow)
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast h.2) (hrow _ h.1)) (ih ht ⟨z,hq,qp,qs⟩)

theorem mixed_sorted_bound {m t:ℕ}(hm:0<m)(loss:ℚ)(p q:Fin t→Fin m→ℚ)(xs:List (MixedRow m t×ℚ))
    (hv:mixedCertValid xs)(eq:∀ k,mixedVector p q xs k=target loss k)
    {F:ℝ→ℝ}{c:Fin m→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin m)),(c i:ℝ)≤B)
    (act:∀ i:Fin m,B≤F (c i))(sorted:Antitone c)
    (cut:∀ j,(∑ r∈range m,subsetAvg univ (r+1) (subsetG M))≤
      (∑ i:Fin m,(p j i:ℝ)*deficit F B (c i))+
      (∑ i:Fin m,(q j i:ℝ)*surplus F B (c i))):
    (1-(loss:ℝ))*M.RB univ≤M.HB univ:=by
  let g (i:Fin m):ℝ:=subsetAvg univ (i.val+1) (subsetG M)
  let y (i:Fin m):ℝ:=surplus F B (c i)
  have cert:=mixed_dot_bound p q xs (value B (F B) (F 0) (fun i=>deficit F B (c i)) y g) hv
    (mixed_model_rows hm M hF muB bounds act sorted p q cut)
  rw [show mixedVector p q xs=target loss from funext eq,target_eval] at cert
  have D:=averaged_D_sum M hF muB bounds m (by simp)
  have E:=averaged_E_sum M muB m (by simp)
  have dFull:subsetAvg (univ:Finset (Fin m)) m (subsetD M)=subsetD M univ:=by simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin m)) (subsetD M)
  have eFull:subsetAvg (univ:Finset (Fin m)) m (subsetE M)=subsetE M univ:=by simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin m)) (subsetE M)
  rw [dFull,←Fin.sum_univ_eq_sum_range] at D
  rw [eFull,←Fin.sum_univ_eq_sum_range] at E
  change subsetD M univ=∑ i:Fin m,g i at D
  have E':subsetE M univ=∑ j:Fin m,∑ i:Fin m,(weight m (j.val+1) i.val:ℝ)*y i:=by
    rw [E]
    apply sum_congr rfl
    intro j hj
    exact avgV_coeff M hF muB act sorted _ (by omega)
  rw [sum_comm] at E'
  rw [←D,←E'] at cert
  unfold subsetD subsetE base at cert
  simp only [card_univ,Fintype.card_fin,horizonN,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one] at cert
  have hp:0<((m:ℝ)+1)*((m:ℝ)+2):=by positivity
  apply (mul_le_mul_left hp).mp
  nlinarith only [cert]

theorem mixed_sorted_strict {m t:ℕ}(hm:0<m)(loss:ℚ)(p q:Fin t→Fin m→ℚ)(xs:List (MixedRow m t×ℚ))
    (hv:mixedCertValid xs)(eq:∀ k,mixedVector p q xs k=target loss k)
    {F:ℝ→ℝ}{c:Fin m→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin m)),(c i:ℝ)≤B)
    (act:∀ i:Fin m,B≤F (c i))(sorted:Antitone c)
    (cut:∀ j,(∑ r∈range m,subsetAvg univ (r+1) (subsetG M))≤
      (∑ i:Fin m,(p j i:ℝ)*deficit F B (c i))+
      (∑ i:Fin m,(q j i:ℝ)*surplus F B (c i)))
    (witness:∃ a∈xs,0<a.2 ∧ dot (mixedCoeff p q a.1)
      (value B (F B) (F 0) (fun i=>deficit F B (c i)) (fun i=>surplus F B (c i))
        (fun i=>subsetAvg univ (i.val+1) (subsetG M)))<0):
    (1-(loss:ℝ))*M.RB univ<M.HB univ:=by
  let g (i:Fin m):ℝ:=subsetAvg univ (i.val+1) (subsetG M)
  let y (i:Fin m):ℝ:=surplus F B (c i)
  have cert:=mixed_dot_strict p q xs (value B (F B) (F 0) (fun i=>deficit F B (c i)) y g) hv
    (mixed_model_rows hm M hF muB bounds act sorted p q cut) witness
  rw [show mixedVector p q xs=target loss from funext eq,target_eval] at cert
  have D:=averaged_D_sum M hF muB bounds m (by simp)
  have E:=averaged_E_sum M muB m (by simp)
  have dFull:subsetAvg (univ:Finset (Fin m)) m (subsetD M)=subsetD M univ:=by simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin m)) (subsetD M)
  have eFull:subsetAvg (univ:Finset (Fin m)) m (subsetE M)=subsetE M univ:=by simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin m)) (subsetE M)
  rw [dFull,←Fin.sum_univ_eq_sum_range] at D
  rw [eFull,←Fin.sum_univ_eq_sum_range] at E
  change subsetD M univ=∑ i:Fin m,g i at D
  have E':subsetE M univ=∑ j:Fin m,∑ i:Fin m,(weight m (j.val+1) i.val:ℝ)*y i:=by
    rw [E]
    apply sum_congr rfl
    intro j hj
    exact avgV_coeff M hF muB act sorted _ (by omega)
  rw [sum_comm] at E'
  rw [←D,←E'] at cert
  unfold subsetD subsetE base at cert
  simp only [card_univ,Fintype.card_fin,horizonN,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one] at cert
  have hp:0<((m:ℝ)+1)*((m:ℝ)+2):=by positivity
  apply (mul_lt_mul_left hp).mp
  nlinarith only [cert]

#print axioms mixed_sorted_bound
#print axioms mixed_sorted_strict
end
end StrongAverage
end HeterogeneousSure
end OrderValue
