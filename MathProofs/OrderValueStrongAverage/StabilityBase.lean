import MathProofs.OrderValueStrongAverage.Cert42
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0

def reducedIndex : Coord 42 → Fin 88
  | Sum.inl i => ⟨i.val,by omega⟩
  | Sum.inr (Sum.inl i) => ⟨3+i.val,by omega⟩
  | Sum.inr (Sum.inr (Sum.inl i)) => ⟨45+i.val,by omega⟩
  | Sum.inr (Sum.inr (Sum.inr _)) => 87

def reducedCoord (i : Fin 88) : Coord 42 :=
  if h:i.val<3 then Sum.inl ⟨i.val,h⟩ else
  if h:i.val<45 then xcoord ⟨i.val-3,by omega⟩ else
  if h:i.val<87 then ycoord ⟨i.val-45,by omega⟩ else gcoord 0

def liftReduced (p : Fin 88→ℚ) : Coord 42→ℚ := p ∘ reducedIndex

def rCoeff42 : Coord 42 → ℚ
  | Sum.inl i => if i=2 then 0 else 1/2
  | Sum.inr (Sum.inr (Sum.inl i)) => (∑ j:Fin 42,weight 42 (j.val+1) i.val)/1892
  | _ => 0

def reducedRow (j:Fin 87):ExtRow 42×ℚ :=
  extCert42.get ⟨j.val,by rw [show extCert42.length=87 by decide]; exact j.isLt⟩

def rowScale (j:Fin 87):ℚ := match (reducedRow j).1 with
  | Sum.inl _ => 1
  | Sum.inr _ => 1/1892

def reducedWeight (j:Fin 87):ℚ := (reducedRow j).2 / (1892*rowScale j)

def realRow (j:Fin 88):Coord 42→ℚ :=
  if h:j.val<87 then fun k => rowScale ⟨j.val,h⟩ * extCoeff (reducedRow ⟨j.val,h⟩).1 k
  else rCoeff42

def rowAt (j i:Fin 88):ℚ := if i=87 then 1892*realRow j (reducedCoord i) else realRow j (reducedCoord i)

def liftScale (z:Coord 42):ℚ := match z with
  | Sum.inr (Sum.inr (Sum.inr _))=>1/1892
  | _=>1

theorem realRow_lift (j:Fin 88)(k:Coord 42):realRow j k=liftScale k*rowAt j (reducedIndex k):=by
  rcases k with k|⟨k|⟨k|k⟩⟩
  · have E:reducedCoord (reducedIndex (Sum.inl k))=Sum.inl k:=by
      simp [reducedCoord,reducedIndex,k.isLt]
    have neq:reducedIndex (Sum.inl k)≠87:=by
      intro h; have T:=congrArg Fin.val h; simp [reducedIndex] at T; omega
    rw [rowAt,if_neg neq,E]; simp [liftScale]
  · have E:reducedCoord (reducedIndex (Sum.inr (Sum.inl k)))=xcoord k:=by
      simp [reducedCoord,reducedIndex,xcoord]; split <;> try omega
    have neq:reducedIndex (Sum.inr (Sum.inl k))≠87:=by
      intro h; have T:=congrArg Fin.val h; simp [reducedIndex] at T; omega
    rw [rowAt,if_neg neq,E]; simp [liftScale,xcoord]
  · have E:reducedCoord (reducedIndex (Sum.inr (Sum.inr (Sum.inl k))))=ycoord k:=by
      simp [reducedCoord,reducedIndex,ycoord]; split <;> try omega
      split <;> try omega
      rfl
    have neq:reducedIndex (Sum.inr (Sum.inr (Sum.inl k)))≠87:=by
      intro h; have T:=congrArg Fin.val h; simp [reducedIndex] at T; omega
    rw [rowAt,if_neg neq,E]; simp [liftScale,ycoord]
  · have E:reducedCoord (reducedIndex (Sum.inr (Sum.inr (Sum.inr k))))=gcoord (0:Fin 42):=by rfl
    rw [rowAt,if_pos (by rfl),E]
    change realRow j (gcoord k)=(1/1892:ℚ)*(1892*realRow j (gcoord (0:Fin 42)))
    rw [show ∀ x:ℚ,(1/1892:ℚ)*(1892*x)=x by intro x;ring]
    unfold realRow
    split
    · rename_i h
      -- Every positive certificate row is either a structural row or an aggregate cut.
      have H:=List.all_eq_true.mp (show extCert42.all (fun p=>match p.1 with
        | .inl (.gapX _) | .inl (.gapY _) => false
        | _ => true)=true by decide +kernel) (reducedRow ⟨j.val,h⟩) (List.get_mem _ _)
      rcases Q:(reducedRow ⟨j.val,h⟩).1 with r|r
      · rw [Q] at H
        cases r <;> simp_all [extCoeff,rowCoeffFast,rowCoeff,unit,gcoord,bcoord,ccoord,ucoord,xcoord,ycoord]
      · cases r <;> rfl
    · rfl

theorem dot_realRow (j:Fin 87)(v:Coord 42→ℝ):
    dot (realRow ⟨j.val,by omega⟩) v=(rowScale j:ℝ)*dot (extCoeff (reducedRow j).1) v:=by
  unfold realRow
  rw [dif_pos j.isLt]
  exact dot_smul _ _ _

theorem rowScale_pos (j:Fin 87):0<rowScale j:=by
  unfold rowScale
  split <;> norm_num

theorem rowWeight_nonneg (j:Fin 87):0≤reducedWeight j:=by
  have H:=extCert42_valid (reducedRow j) (List.get_mem _ _)
  unfold reducedWeight
  exact div_nonneg H.2 (mul_nonneg (by norm_num) (rowScale_pos j).le)

theorem ext_vector_as_sum (xs:List (ExtRow 42×ℚ))(k:Coord 42):
    extVector xs k=∑ i:Fin xs.length,(xs.get i).2*extCoeff (xs.get i).1 k:=by
  induction xs with
  | nil=>simp [extVector]
  | cons p ps ih=>
    rw [extVector,ih]
    change _ = ∑ i:Fin (ps.length+1), _
    rw [Fin.sum_univ_succ]
    rfl

theorem weightedRowSum (v:Coord 42→ℝ):
    ∑ j:Fin 87,(reducedWeight j:ℝ)*dot (realRow ⟨j.val,by omega⟩) v=
      dot (target (338913915439/45745262998392:ℚ)) v/1892:=by
  have L:extCert42.length=87:=by decide
  have E: (fun k=>∑ j:Fin 87,(reducedRow j).2*extCoeff (reducedRow j).1 k)=extVector extCert42:=by
    funext k
    rw [ext_vector_as_sum]
    -- index transport
    exact Fintype.sum_equiv (finCongr L.symm) _ _ (by intro i; rfl)
  have D:=congrArg (fun p=>dot p v) E
  change dot (fun k=>∑ j:Fin 87,(reducedRow j).2*extCoeff (reducedRow j).1 k) v=dot (extVector extCert42) v at D
  rw [dot_sum] at D
  simp_rw [dot_smul] at D
  rw [show extVector extCert42=target (338913915439/45745262998392:ℚ) from funext extCert42_eq] at D
  rw [←D,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [dot_realRow]
  unfold reducedWeight
  push_cast
  have h: (rowScale j:ℝ)≠0:=by exact_mod_cast (rowScale_pos j).ne'
  field_simp
  <;> ring

/-- Linear functional for the actual revealed stopping value. -/
theorem rCoeff_eval (B C μ:ℝ)(x y g:Fin 42→ℝ):
    dot rCoeff42 (value B C μ x y g)=
      B/2+C/2+(∑ i:Fin 42,∑ j:Fin 42,(weight 42 (j.val+1) i.val:ℝ)*y i)/1892:=by
  simp [dot,Fintype.sum_sum_type,rCoeff42,value,Rat.cast_div,Fin.sum_univ_three]
  rw [Finset.sum_div]
  rw [show 2⁻¹*B=B/2 by ring,show 2⁻¹*C=C/2 by ring]
  apply congrArg (fun z:ℝ=>B/2+C/2+z)
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.sum_mul]
  ring

theorem target_value_actual {F:ℝ→ℝ}{c:Fin 42→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 42)),(c i:ℝ)≤B)
    (act:∀ i:Fin 42,B≤F (c i))(sorted:Antitone c):
    let v:=value B (F B) (F 0) (fun i=>deficit F B (c i)) (fun i=>surplus F B (c i))
      (fun i=>subsetAvg univ (i.val+1) (subsetG M))
    dot rCoeff42 v=M.RB univ ∧
    dot (target (338913915439/45745262998392:ℚ)) v/1892 =
      (45406349082953/45745262998392:ℝ)*M.RB univ-M.HB univ:=by
  dsimp only
  let g (i:Fin 42):ℝ:=subsetAvg univ (i.val+1) (subsetG M)
  let y (i:Fin 42):ℝ:=surplus F B (c i)
  have D:=averaged_D_sum M hF muB bounds 42 (by simp)
  have E:=averaged_E_sum M muB 42 (by simp)
  have dFull:subsetAvg (univ:Finset (Fin 42)) 42 (subsetD M)=subsetD M univ:=by simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 42)) (subsetD M)
  have eFull:subsetAvg (univ:Finset (Fin 42)) 42 (subsetE M)=subsetE M univ:=by simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 42)) (subsetE M)
  rw [dFull,←Fin.sum_univ_eq_sum_range] at D
  rw [eFull,←Fin.sum_univ_eq_sum_range] at E
  change subsetD M univ=∑ i:Fin 42,g i at D
  have E':subsetE M univ=∑ j:Fin 42,∑ i:Fin 42,(weight 42 (j.val+1) i.val:ℝ)*y i:=by
    rw [E]
    apply sum_congr rfl
    intro j hj
    exact avgV_coeff M hF muB act sorted _ (by omega)
  rw [sum_comm] at E'
  constructor
  · rw [rCoeff_eval]
    change B/2+F B/2+(∑ i:Fin 42,∑ j:Fin 42,(weight 42 (j.val+1) i.val:ℝ)*y i)/1892=_
    rw [←E']
    unfold subsetE base
    norm_num
    <;> ring
  · rw [target_eval]
    change ((∑ i:Fin 42,g i)-((338913915439/45745262998392:ℚ):ℝ)*((horizonN 42:ℝ)/2*B+(horizonN 42:ℝ)/2*F B+
      ∑ i:Fin 42,∑ j:Fin 42,(weight 42 (j.val+1) i.val:ℝ)*y i))/1892=_
    rw [←D,←E']
    unfold subsetD subsetE base horizonN
    norm_num
    <;> ring

#print axioms realRow_lift
#print axioms weightedRowSum
#print axioms target_value_actual
end
end StrongAverage
end HeterogeneousSure
end OrderValue
