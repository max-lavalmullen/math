import MathProofs.OrderValueStrongAverage.StabilityEncode
import MathProofs.OrderValueStrongAverage.StabilityProfile
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0

def linearRow (j:Fin 88)(z:Fin 88→ℝ):ℝ:=∑ i:Fin 88,(rowAt j i:ℝ)*z i

theorem weightedRow_linear (z:Fin 88→ℝ):
    ∑ j:Fin 87,(reducedWeight j:ℝ)*linearRow ⟨j.val,by omega⟩ z=
      z 87-(338913915439/45745262998392:ℝ)*linearRow 87 z:=by
  unfold linearRow
  simp_rw [mul_sum,←mul_assoc]
  rw [sum_comm]
  simp_rw [←sum_mul]
  have C (i:Fin 88):(∑ j:Fin 87,(reducedWeight j:ℝ)*(rowAt ⟨j.val,by omega⟩ i:ℝ))=
    (if i=87 then (1:ℝ) else 0)-(338913915439/45745262998392:ℝ)*(rowAt 87 i:ℝ):=by
    have H:=weightedRowAt i
    have E:=congrArg (fun q:ℚ=>(q:ℝ)) H
    push_cast at E
    by_cases h:i=87 <;> simp only [h,if_true,if_false,Rat.cast_one,Rat.cast_zero] at E ⊢ <;> exact E
  simp_rw [C,sub_mul,sum_sub_distrib,mul_assoc]
  rw [←mul_sum]
  have E:(∑ x:Fin 88,(if x=87 then (1:ℝ) else 0)*z x)=z 87:=by
    simp
  rw [E]

/-- Every feasible vector of the reduced 88-dimensional certificate is rigid,
not just a vector arising from a specific stochastic law. -/
theorem profile42_face (z:Fin 88→ℝ)
    (hrow:∀ j:Fin 87,linearRow ⟨j.val,by omega⟩ z≤0):
    let R:=linearRow 87 z
    let η:=(338913915439/45745262998392:ℝ)*R-z 87
    0≤η ∧ ∀ k:Fin 88,|z k-(profile42 k:ℝ)*R|≤217086*η:=by
  dsimp only
  let v:=encodeReduced z
  let R:=linearRow 87 z
  let η:=(338913915439/45745262998392:ℝ)*R-z 87
  have hr:∀ j:Fin 87,dot (realRow ⟨j.val,by omega⟩) v≤0:=by
    intro j
    rw [encoded_row]
    exact hrow j
  have r:dot rCoeff42 v=R:=by
    change dot (realRow 87) v=_
    rw [encoded_row]
    rfl
  have gap:∑ j:Fin 87,(reducedWeight j:ℝ)*dot (realRow ⟨j.val,by omega⟩) v= -η:=by
    change (∑ j:Fin 87,(reducedWeight j:ℝ)*dot (realRow ⟨j.val,by omega⟩) (encodeReduced z))= -η
    simp_rw [encoded_row]
    change (∑ j:Fin 87,(reducedWeight j:ℝ)*linearRow ⟨j.val,by omega⟩ z)=_
    rw [weightedRow_linear]
    dsimp [η,R]
    ring
  have nonpos:∑ j:Fin 87,(reducedWeight j:ℝ)*dot (realRow ⟨j.val,by omega⟩) v≤0:=
    sum_nonpos fun j _=>mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast rowWeight_nonneg j) (hr j)
  rw [gap] at nonpos
  refine ⟨neg_nonpos.mp nonpos,?_⟩
  intro k
  have H:=profile42_stable v hr R η r gap k
  change |dot (liftUnit k) (encodeReduced z)-(profile42 k:ℝ)*R|≤217086*η at H
  rw [encoded_unit] at H
  exact H

theorem profile42_unique (z:Fin 88→ℝ)
    (hrow:∀ j:Fin 87,linearRow ⟨j.val,by omega⟩ z≤0)
    (r:linearRow 87 z=1)(d:z 87=(338913915439/45745262998392:ℝ)):
    ∀ k:Fin 88,z k=(profile42 k:ℝ):=by
  have H:=(profile42_face z hrow).2
  rw [r,d,mul_one,sub_self,mul_zero] at H
  intro k
  have P:=H k
  rw [mul_one] at P
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm P (abs_nonneg _)))

#print axioms profile42_face
#print axioms profile42_unique
end
end StrongAverage
end HeterogeneousSure
end OrderValue
