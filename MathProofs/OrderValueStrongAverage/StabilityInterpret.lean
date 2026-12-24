import MathProofs.OrderValueStrongAverage.StabilityBase
import MathProofs.OrderValueHeterogeneousSure.Strict
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

def xIndex (i:Fin 42):Fin 88:=⟨3+i.val,by omega⟩
def yIndex (i:Fin 42):Fin 88:=⟨45+i.val,by omega⟩

theorem reducedCoord_x (i:Fin 42):reducedCoord (xIndex i)=xcoord i:=by
  simp [reducedCoord,xIndex,xcoord];split <;> try omega

theorem reducedCoord_y (i:Fin 42):reducedCoord (yIndex i)=ycoord i:=by
  simp [reducedCoord,yIndex,ycoord]; split <;> try omega
  split <;> try omega
  rfl

theorem reducedIndex_coord (k:Fin 88):reducedIndex (reducedCoord k)=k:=by
  unfold reducedCoord
  split
  · apply Fin.ext; rfl
  · split
    · apply Fin.ext; simp [reducedIndex,xcoord];omega
    · split
      · apply Fin.ext; simp [reducedIndex,ycoord];omega
      · apply Fin.ext; simp [reducedIndex,gcoord];omega

theorem lift_eq_unit (k:Fin 88)(hk:k≠87):
    (fun z=>liftScale z*(if k=reducedIndex z then 1 else 0))=unit (reducedCoord k):=by
  funext z
  have E:reducedIndex (reducedCoord k)=k:=reducedIndex_coord k
  rcases z with z|⟨z|⟨z|z⟩⟩
  · have K:reducedCoord (reducedIndex (Sum.inl z))=Sum.inl z:=by simp [reducedCoord,reducedIndex,z.isLt]
    change 1*(if k=reducedIndex (Sum.inl z) then 1 else 0)=_
    rw [one_mul];unfold unit
    by_cases h:k=reducedIndex (Sum.inl z)
    · rw [if_pos h,h,K,if_pos rfl]
    · rw [if_neg h,if_neg];intro h';apply h
      rw [←E,h']
  · have K:reducedCoord (reducedIndex (xcoord z))=xcoord z:=reducedCoord_x z
    change 1*(if k=reducedIndex (xcoord z) then 1 else 0)=unit _ (xcoord z)
    rw [one_mul];unfold unit
    by_cases h:k=reducedIndex (xcoord z)
    · rw [if_pos h,h,K,if_pos rfl]
    · rw [if_neg h,if_neg];intro h';apply h
      rw [←E,h']
  · have K:reducedCoord (reducedIndex (ycoord z))=ycoord z:=reducedCoord_y z
    change 1*(if k=reducedIndex (ycoord z) then 1 else 0)=unit _ (ycoord z)
    rw [one_mul];unfold unit
    by_cases h:k=reducedIndex (ycoord z)
    · rw [if_pos h,h,K,if_pos rfl]
    · rw [if_neg h,if_neg];intro h';apply h
      rw [←E,h']
  · change (1/1892:ℚ)*(if k=87 then 1 else 0)=unit _ (gcoord z)
    rw [if_neg hk,mul_zero]
    unfold unit
    rw [if_neg]
    intro h
    apply hk
    rw [←E,h]
    rfl

theorem lifted_gap_eval (B C μ:ℝ)(x y g:Fin 42→ℝ):
    dot (fun z=>liftScale z*(if (87:Fin 88)=reducedIndex z then 1 else 0)) (value B C μ x y g)=
      (∑ i:Fin 42,g i)/1892:=by
  simp [dot,Fintype.sum_sum_type,liftScale,reducedIndex,value]
  have h (i:Fin 3):¬(87:Fin 88)=⟨i.val,by omega⟩:=by
    intro e; have t:=congrArg Fin.val e; simp at t; omega
  have hx (i:Fin 42):¬(87:Fin 88)=⟨3+i.val,by omega⟩:=by
    intro e; have t:=congrArg Fin.val e; simp at t; omega
  have hy (i:Fin 42):¬(87:Fin 88)=⟨45+i.val,by omega⟩:=by
    intro e; have t:=congrArg Fin.val e; simp at t; omega
  simp [h,hx,hy]
  rw [←Finset.mul_sum]
  ring

/-- All feasible optimal stopping panels have per-row nonpositive residual. -/
theorem actual_row_nonpos {F:ℝ→ℝ}{c:Fin 42→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 42)),(c i:ℝ)≤B)
    (act:∀ i:Fin 42,B≤F (c i))(sorted:Antitone c):
    let v:=value B (F B) (F 0) (fun i=>deficit F B (c i)) (fun i=>surplus F B (c i))
      (fun i=>subsetAvg univ (i.val+1) (subsetG M))
    ∀ j:Fin 87, dot (realRow ⟨j.val,by omega⟩) v≤0:=by
  dsimp only
  intro j
  rw [dot_realRow]
  apply mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (rowScale_pos j).le)
  exact ext_model_rows (by decide) M hF muB bounds act sorted _ (extCert42_valid _ (List.get_mem _ _)).1

/-- The actual sure value is squeezed by two affine expressions even when
the effective strike is max(c,μ). -/
theorem squeeze_actual_strike {F:ℝ→ℝ}(hF:StageShape F){B c R K b u x y:ℝ}
    (c0:0≤c)(hK:0≤K)(hx:x+y=u)
    (hb:|B-b*R|≤K)(hu:|F 0-u*R|≤K)
    (hd:|deficit F B c-x*R|≤K)(hs:|surplus F B c-y*R|≤K):
    |c-(b-x)*R|≤3*K ∧ 0≤F 0+c-F c ∧ F 0+c-F c≤3*K:=by
  have hb' : -K≤B-b*R := (abs_le.mp hb).1
  have hb'':= (abs_le.mp hb).2
  have hu':= (abs_le.mp hu).1
  have hu'':= (abs_le.mp hu).2
  have hd':= (abs_le.mp hd).1
  have hd'':= (abs_le.mp hd).2
  have hs':= (abs_le.mp hs).1
  have hs'':= (abs_le.mp hs).2
  have uc:=hF.upper c c0
  have A: c≤B-deficit F B c:=by unfold deficit; linarith only [le_max_left c (F 0)]
  have L:B+surplus F B c-F 0≤c:=by unfold surplus; linarith only [uc]
  have X: F 0+c-F c≤F 0-deficit F B c-surplus F B c:=by unfold surplus;linarith only [A]
  have hxR: x*R+y*R=u*R:=by rw [←add_mul,hx]
  constructor
  · rw [abs_le]
    constructor <;> nlinarith only [hb',hb'',hu',hu'',hd',hd'',hs',hs'',L,A,hxR,hK]
  · constructor
    · linarith only [uc]
    · nlinarith only [X,hu'',hd',hs',hxR]

/-- Stop-loss slack is the expected truncated first moment for an actual
nonnegative integrable offer. -/
theorem truncated_expectation_eq {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)(c:ℝ):
    integralStage P X 0+c-integralStage P X c=∫ w,min (X w) c ∂P:=by
  unfold integralStage
  have E:(fun w=>max (X w) (0:ℝ))=ᵐ[P] X:=px.mono fun w h=>max_eq_left h
  rw [integral_congr_ae E]
  have ic:Integrable (fun _:Ω=>c) P:=integrable_const _
  have imax:Integrable (fun w=>max (X w) c) P:=ix.sup ic
  have h:=integral_sub (ix.add ic) imax
  change (∫ a,(X a+c)-max (X a) c ∂P)=(∫ a,X a+c ∂P)-(∫ a,max (X a) c ∂P) at h
  rw [integral_add ix ic,integral_const,show P.real Set.univ=1 by simp [measureReal_def],one_smul] at h
  rw [←h]
  apply integral_congr_ae
  filter_upwards with w
  linarith only [min_add_max (X w) c]
  
#print axioms lift_eq_unit
#print axioms squeeze_actual_strike
#print axioms truncated_expectation_eq
end
end StrongAverage
end HeterogeneousSure
end OrderValue
