import MathProofs.OrderValueStrongAverage.StabilityInterpret
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

def tailWeight42:ℚ:=723198525079/1635393152192514

theorem selected_deficit_row : (reducedRow (4:Fin 87)).1=Sum.inl (.deficit (2:Fin 42)):=by rfl
theorem selected_scale : rowScale (4:Fin 87)=1:=by rfl
theorem selected_weight : reducedWeight (4:Fin 87)=tailWeight42:=by decide +kernel

/-- The selected positive dual multiplier controls the real stop-loss slack
far more tightly than the full inverse controls individual coordinates. -/
theorem selected_truncation_bound {F:ℝ→ℝ}{c:Fin 42→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 42)),(c i:ℝ)≤B)
    (act:∀ i:Fin 42,B≤F (c i))(sorted:Antitone c):
    let η:=M.HB univ-(45406349082953/45745262998392:ℝ)*M.RB univ
    (tailWeight42:ℝ)*(F 0+(c 2:ℝ)-F (c 2))≤η:=by
  dsimp only
  let v:=value B (F B) (F 0) (fun i=>deficit F B (c i)) (fun i=>surplus F B (c i))
      (fun i=>subsetAvg univ (i.val+1) (subsetG M))
  have vals:=target_value_actual M hF muB bounds act sorted
  have K:=weightedRowSum v
  rw [vals.2] at K
  have row:=actual_row_nonpos M hF muB bounds act sorted
  have nonpos (j:Fin 87):0≤-((reducedWeight j:ℝ)*dot (realRow ⟨j.val,by omega⟩) v):=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast rowWeight_nonneg j) (row j))
  have H:=Finset.single_le_sum (f:=fun j:Fin 87=>-((reducedWeight j:ℝ)*dot (realRow ⟨j.val,by omega⟩) v))
    (fun j (_:j∈(univ:Finset (Fin 87)))=>nonpos j) (mem_univ (4:Fin 87))
  dsimp only at H
  rw [Finset.sum_neg_distrib,K,selected_weight,dot_realRow,selected_scale,selected_deficit_row] at H
  change -((tailWeight42:ℝ)*(((1:ℚ):ℝ)*dot (rowCoeffFast (.deficit (2:Fin 42))) v)) ≤ _ at H
  rw [funext (rowCoeffFast_eq (.deficit (2:Fin 42))),row_eval] at H
  change -((tailWeight42:ℝ)*(((1:ℚ):ℝ)*
    (-F 0+deficit F B (c 2)+surplus F B (c 2))))≤ _ at H
  norm_num only [Rat.cast_one,mul_one] at H
  have T:F 0+(c 2:ℝ)-F (c 2)≤F 0-deficit F B (c 2)-surplus F B (c 2):=by
    unfold deficit surplus
    linarith only [le_max_left (c 2:ℝ) (F 0)]
  have tp:0≤(tailWeight42:ℝ):=by norm_num [tailWeight42]
  have L:=mul_le_mul_of_nonneg_left T tp
  linarith only [L,H]

theorem selected_truncation_bound_simple {F:ℝ→ℝ}{c:Fin 42→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 42)),(c i:ℝ)≤B)
    (act:∀ i:Fin 42,B≤F (c i))(sorted:Antitone c):
    let η:=M.HB univ-(45406349082953/45745262998392:ℝ)*M.RB univ
    F 0+(c 2:ℝ)-F (c 2)≤2262*η:=by
  dsimp only
  have T:=selected_truncation_bound M hF muB bounds act sorted
  dsimp only at T
  have L:=hF.upper (c 2) (NNReal.coe_nonneg _)
  have w:(1/2262:ℝ)≤(tailWeight42:ℝ):=by norm_num [tailWeight42]
  have E:=mul_le_mul_of_nonneg_right w (show 0≤F 0+(c 2:ℝ)-F (c 2) by linarith only [L])
  linarith only [T,E]

#print axioms selected_truncation_bound
#print axioms selected_truncation_bound_simple
end
end StrongAverage
end HeterogeneousSure
end OrderValue
