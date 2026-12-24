import MathProofs.OrderValueStrongAverage.StabilityInterpret
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0

def encodeReduced (z:Fin 88→ℝ):Coord 42→ℝ :=
  value (z 0) (z 1) (z 2) (fun i=>z (xIndex i)) (fun i=>z (yIndex i)) (fun _=>1892*z 87/42)

def liftUnit (k:Fin 88):Coord 42→ℚ:=fun z=>liftScale z*(if k=reducedIndex z then 1 else 0)

theorem encode_small (z:Fin 88→ℝ)(k:Fin 88)(hk:k≠87):
    encodeReduced z (reducedCoord k)=z k:=by
  unfold reducedCoord
  split
  · rename_i h
    let i:Fin 3:=⟨k.val,h⟩
    change value (z 0) (z 1) (z 2) _ _ _ (Sum.inl i)=z k
    by_cases h0:i=0
    · have eq:k=0:=by apply Fin.ext; exact congrArg (fun x:Fin 3=>x.val) h0
      simp [value,h0,eq]
    · by_cases h1:i=1
      · have eq:k=1:=by apply Fin.ext; exact congrArg (fun x:Fin 3=>x.val) h1
        simp [value,h0,h1,eq]
      · have eq:k=2:=by
          apply Fin.ext
          have a:i.val≠0:=fun e=>h0 (Fin.ext e)
          have b:i.val≠1:=fun e=>h1 (Fin.ext e)
          change i.val=2
          omega
        simp [value,h0,h1,eq]
  · rename_i h
    split
    · rename_i h'
      change z (xIndex ⟨k.val-3,by omega⟩)=z k
      congr 1;apply Fin.ext;simp [xIndex];omega
    · rename_i h'
      split
      · rename_i h''
        change z (yIndex ⟨k.val-45,by omega⟩)=z k
        congr 1;apply Fin.ext;simp [yIndex];omega
      · rename_i h''
        exfalso;apply hk;apply Fin.ext;simp;omega

theorem encoded_unit (z:Fin 88→ℝ)(k:Fin 88):dot (liftUnit k) (encodeReduced z)=z k:=by
  by_cases hk:k=87
  · rw [hk]
    unfold liftUnit encodeReduced
    rw [lifted_gap_eval]
    simp [Fintype.card_fin,nsmul_eq_mul]
    ring
  · unfold liftUnit
    rw [lift_eq_unit k hk,dot_unit]
    exact encode_small z k hk

theorem encoded_row (z:Fin 88→ℝ)(j:Fin 88):
    dot (realRow j) (encodeReduced z)=∑ i:Fin 88,(rowAt j i:ℝ)*z i:=by
  have E:realRow j=fun k=>∑ i:Fin 88,rowAt j i*liftUnit i k:=by
    funext k
    rw [realRow_lift,sum_eq_single (reducedIndex k)]
    · simp [liftUnit];ring
    · intro i hi ne;simp [liftUnit,ne]
    · simp
  rw [E,dot_sum]
  simp_rw [dot_smul,encoded_unit]

theorem weightedRowAt (i:Fin 88):
    ∑ j:Fin 87,reducedWeight j*rowAt ⟨j.val,by omega⟩ i=
      (if i=87 then 1 else 0)-(338913915439/45745262998392:ℚ)*rowAt 87 i:=by
  -- Probe the exact functional identity on the standard basis; no new
  -- numerical identities are assumed.
  let z:Fin 88→ℝ:=fun j=>if j=i then 1 else 0
  have H:=weightedRowSum (encodeReduced z)
  simp_rw [encoded_row] at H
  have lhs (j:Fin 87):(∑ k:Fin 88,(rowAt ⟨j.val,by omega⟩ k:ℝ)*z k)=(rowAt ⟨j.val,by omega⟩ i:ℝ):=by simp [z]
  simp_rw [lhs] at H
  have R:dot rCoeff42 (encodeReduced z)=(rowAt 87 i:ℝ):=by
    have H:=encoded_row z 87
    change dot rCoeff42 (encodeReduced z)=_ at H
    simpa [z] using H
  have D:dot (liftUnit 87) (encodeReduced z)=z 87:=encoded_unit z 87
  -- Express target functional as N times the reduced gap minus loss times R.
  have E:(fun k=>target (338913915439/45745262998392:ℚ) k)=
      fun k=>1892*liftUnit 87 k-(338913915439/45745262998392:ℚ)*1892*rCoeff42 k:=by
    funext k
    rw [←targetFast_eq]
    rcases k with k|⟨k|⟨k|k⟩⟩
    · fin_cases k <;> decide +kernel
    · have neq:(87:Fin 88)≠reducedIndex (xcoord k):=by intro h;have t:=congrArg Fin.val h;simp [reducedIndex,xcoord] at t;omega
      change (87:Fin 88)≠reducedIndex (Sum.inr (Sum.inl k)) at neq
      simp [targetFast,liftUnit,liftScale,rCoeff42,neq]
    · have neq:(87:Fin 88)≠reducedIndex (ycoord k):=by intro h;have t:=congrArg Fin.val h;simp [reducedIndex,ycoord] at t;omega
      change (87:Fin 88)≠reducedIndex (Sum.inr (Sum.inr (Sum.inl k))) at neq
      simp [targetFast,liftUnit,liftScale,rCoeff42,neq]
      <;> ring
    · simp [targetFast,liftUnit,liftScale,rCoeff42,reducedIndex,gcoord]
      <;> norm_num
  change target (338913915439/45745262998392:ℚ)=_ at E
  rw [E,dot_sub,dot_smul,dot_smul,D,R] at H
  have HH:(∑ j:Fin 87,(reducedWeight j:ℝ)*(rowAt ⟨j.val,by omega⟩ i:ℝ))=
    (if i=87 then (1:ℝ) else 0)-(338913915439/45745262998392:ℝ)*(rowAt 87 i:ℝ):=by
    by_cases h:i=87
    · subst i;norm_num [z] at H ⊢
      linarith only [H]
    · have nh:(87:Fin 88)≠i:=Ne.symm h
      simp [z,nh,h] at H ⊢
      push_cast at H
      linarith only [H]
  apply (Rat.cast_injective (α:=ℝ))
  push_cast
  by_cases h:i=87 <;> simp only [h,if_true,if_false,Rat.cast_one,Rat.cast_zero] at HH ⊢ <;> exact HH

#print axioms encoded_unit
#print axioms encoded_row
#print axioms weightedRowAt
end
end StrongAverage
end HeterogeneousSure
end OrderValue
