import MathProofs.OrderValueStrongAverage.ExtendedCertificate
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

theorem ext_dot_strict {m:ℕ}(xs:List (ExtRow m×ℚ))(v:Coord m→ℝ)
    (hv:extCertValid xs)(hrow:∀ r:ExtRow m,extValid r → dot (extCoeff r) v≤0)
    (witness:∃ p∈xs,0<p.2 ∧ dot (extCoeff p.1) v<0):
    dot (extVector xs) v<0:=by
  induction xs with
  | nil=>simp at witness
  | cons p ps ih=>
    have h:=hv p (by simp)
    have ht:extCertValid ps:=fun q hq=>hv q (List.mem_cons_of_mem p hq)
    change dot (fun k=>p.2*extCoeff p.1 k+extVector ps k) _<0
    rw [dot_add,dot_smul]
    obtain ⟨q,hq,qp,qs⟩:=witness
    rcases List.mem_cons.mp hq with rfl|hq
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by exact_mod_cast qp) qs) (ext_dot_bound ps v ht hrow)
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast h.2) (hrow _ h.1)) (ih ht ⟨q,hq,qp,qs⟩)

theorem extended_sorted_strict {m:ℕ}(hm:0<m)(loss:ℚ)(xs:List (ExtRow m×ℚ))
    (hv:extCertValid xs)(eq:∀ k,extVector xs k=target loss k)
    {F:ℝ→ℝ}{c:Fin m→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin m)),(c i:ℝ)≤B)
    (act:∀ i:Fin m,B≤F (c i))(sorted:Antitone c)
    (witness:∃ p∈xs,0<p.2 ∧ dot (extCoeff p.1)
      (value B (F B) (F 0) (fun i=>deficit F B (c i)) (fun i=>surplus F B (c i))
        (fun i=>subsetAvg univ (i.val+1) (subsetG M)))<0):
    (1-(loss:ℝ))*M.RB univ<M.HB univ:=by
  let g (i:Fin m):ℝ:=subsetAvg univ (i.val+1) (subsetG M)
  let y (i:Fin m):ℝ:=surplus F B (c i)
  have cert:=ext_dot_strict xs (value B (F B) (F 0) (fun i=>deficit F B (c i)) y g) hv
    (ext_model_rows hm M hF muB bounds act sorted) witness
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
  apply (mul_lt_mul_left hp).mp
  nlinarith only [cert]

/-- Every deficit-surplus row is strictly slack if the actual stage has
strict positive-strike upper bound and the active label must be positive. -/
theorem deficit_row_strict {F:ℝ→ℝ}{B c:ℝ}(hF:StageShape F)(muB:F 0<B)
    (strict:∀ t>0,F t<F 0+t)(c0:0≤c)(active:B≤F c):
    -F 0+deficit F B c+surplus F B c<0:=by
  have cp:0<c:=by
    by_contra! h
    have e:c=0:=le_antisymm h c0
    rw [e] at active
    linarith
  have K:=strict c cp
  unfold deficit surplus
  linarith only [K,le_max_left c (F 0)]

#print axioms extended_sorted_strict
#print axioms deficit_row_strict
end
end StrongAverage
end HeterogeneousSure
end OrderValue
