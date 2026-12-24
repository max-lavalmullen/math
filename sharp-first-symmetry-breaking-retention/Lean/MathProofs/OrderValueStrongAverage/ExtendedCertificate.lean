import MathProofs.OrderValueStrongAverage.CutData
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

abbrev ExtRow (m:ℕ):=Row m ⊕ Option (CutData m)
def extraCoeff {m:ℕ}(x y:Fin m→ℚ)(k:Coord m):ℚ:=
  match k with
  | Sum.inl _=>0
  | Sum.inr (Sum.inl i)=> -x i
  | Sum.inr (Sum.inr (Sum.inl i))=> -y i
  | Sum.inr (Sum.inr (Sum.inr _))=>1

def extCoeff {m:ℕ}(r:ExtRow m)(k:Coord m):ℚ:=
  match r with
  | Sum.inl r=>rowCoeffFast r k
  | Sum.inr none=>extraCoeff (fun _=>1) (fun _=>0) k
  | Sum.inr (some d)=>extraCoeff (dataX d) (dataY d) k

def extValid {m:ℕ}(r:ExtRow m):Prop:=
  match r with
  | Sum.inl r=>validRow r
  | Sum.inr none=>True
  | Sum.inr (some d)=>validCut d

def extVector {m:ℕ}(xs:List (ExtRow m×ℚ))(k:Coord m):ℚ:=
  match xs with
  | []=>0
  | p::ps=>p.2*extCoeff p.1 k+extVector ps k

def extCertValid {m:ℕ}(xs:List (ExtRow m×ℚ)):Prop:=
  ∀ p∈xs,extValid p.1 ∧ 0≤p.2

theorem ext_valid_nil {m:ℕ}:extCertValid ([] : List (ExtRow m×ℚ)):=by simp [extCertValid]

theorem ext_valid_cons {m:ℕ}{p:ExtRow m×ℚ}{ps:List (ExtRow m×ℚ)}
    (hp:extValid p.1 ∧ 0≤p.2)(hs:extCertValid ps):extCertValid (p::ps):=by
  intro q hq
  rcases List.mem_cons.mp hq with h|h
  · simpa [h] using hp
  · exact hs q h

theorem ext_dot_bound {m:ℕ}(xs:List (ExtRow m×ℚ))(v:Coord m→ℝ)
    (hv:extCertValid xs)(hrow:∀ r:ExtRow m,extValid r → dot (extCoeff r) v≤0):
    dot (extVector xs) v≤0:=by
  induction xs with
  | nil=>simp [extVector,dot]
  | cons p ps ih=>
    have h:=hv p (by simp)
    have ht:extCertValid ps:=fun q hq=>hv q (List.mem_cons_of_mem p hq)
    change dot (fun k=>p.2*extCoeff p.1 k+extVector ps k) _≤0
    rw [dot_add,dot_smul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast h.2) (hrow _ h.1)) (ih ht)

theorem extra_eval {m:ℕ}(p q:Fin m→ℚ)(B C μ:ℝ)(x y g:Fin m→ℝ):
    dot (extraCoeff p q) (value B C μ x y g)=
      (∑ i:Fin m,g i)-(∑ i:Fin m,(p i:ℝ)*x i)-(∑ i:Fin m,(q i:ℝ)*y i):=by
  simp [dot,Fintype.sum_sum_type,extraCoeff,value,neg_mul,sum_neg_distrib]
  ring

theorem ext_model_rows {m:ℕ}(hm:0<m){F:ℝ→ℝ}{c:Fin m→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin m)),(c i:ℝ)≤B)
    (act:∀ i:Fin m,B≤F (c i))(sorted:Antitone c)
    (r:ExtRow m)(valid:extValid r):
    dot (extCoeff r) (value B (F B) (F 0) (fun i=>deficit F B (c i)) (fun i=>surplus F B (c i))
      (fun i=>subsetAvg univ (i.val+1) (subsetG M)))≤0:=by
  rcases r with r|r
  · rw [show extCoeff (Sum.inl r)=rowCoeff r from funext (rowCoeffFast_eq r),row_eval]
    exact model_rows M hF muB bounds act sorted r valid
  · cases r with
    | none =>
      change dot (extraCoeff (fun _=>1) (fun _=>0)) _≤0
      rw [extra_eval]
      simp only [Rat.cast_one,one_mul,Rat.cast_zero,zero_mul,sum_const_zero,sub_zero]
      have K:(∑ i:Fin m,subsetAvg univ (i.val+1) (subsetG M))≤∑ _:Fin m,xAvg F B c univ:=by
        apply sum_le_sum
        intro i hi
        exact averaged_G_le_x M hF muB (fun j _=>act j) (i.val+1) (by omega) (by simpa using Nat.succ_le_of_lt i.isLt)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at K
      unfold xAvg average at K
      simp only [card_univ,Fintype.card_fin] at K
      have mp:0<(m:ℝ):=by exact_mod_cast hm
      have eq:(m:ℝ)*((∑ i:Fin m,deficit F B (c i))/(m:ℝ))=∑ i:Fin m,deficit F B (c i):=by field_simp
      rw [eq] at K
      exact sub_nonpos.mpr K
    | some d =>
      change dot (extraCoeff (dataX d) (dataY d)) _≤0
      rw [extra_eval]
      have K:=validCut_bound M hF muB act sorted d valid
      rw [←Fin.sum_univ_eq_sum_range] at K
      linarith only [K]

theorem extended_sorted_bound {m:ℕ}(hm:0<m)(loss:ℚ)(xs:List (ExtRow m×ℚ))
    (hv:extCertValid xs)(eq:∀ k,extVector xs k=target loss k)
    {F:ℝ→ℝ}{c:Fin m→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin m)),(c i:ℝ)≤B)
    (act:∀ i:Fin m,B≤F (c i))(sorted:Antitone c):
    (1-(loss:ℝ))*M.RB univ≤M.HB univ:=by
  let g (i:Fin m):ℝ:=subsetAvg univ (i.val+1) (subsetG M)
  let y (i:Fin m):ℝ:=surplus F B (c i)
  have cert:=ext_dot_bound xs (value B (F B) (F 0) (fun i=>deficit F B (c i)) y g) hv
    (ext_model_rows hm M hF muB bounds act sorted)
  rw [show extVector xs=target loss from funext eq,target_eval] at cert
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

#print axioms extended_sorted_bound
end
end StrongAverage
end HeterogeneousSure
end OrderValue
