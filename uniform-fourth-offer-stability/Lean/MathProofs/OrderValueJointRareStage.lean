import MathProofs.OrderValueJointJetStage
import MathProofs.OrderValueJointExcess
namespace OrderValue
open Filter Set Topology MeasureTheory
noncomputable section

def jointStageARare (s da e t:ℝ):ℝ:=
  if e=0 then jointStageA s da e t else
  e^2*max ((jLo s+e*da)/e^2) t+(1-e^2)*t

theorem rightJet_jointARare {f:ℝ→ℝ}{v d:ℝ}(s da:ℝ)(a0:0<jLo s)(hf:RightJet f v d):
    RightJet (fun e=>jointStageARare s da e (f e)) (jLo s+v) (da+d):=by
  have E:=rightJet_affine 0 1
  have E0:RightJet (fun e=>e) 0 1:=by simpa using E
  have E2:RightJet (fun e=>e^2) 0 0:=by
    convert rightJet_mul E0 E0 using 1 <;> simp [pow_two]
  have Small:RightJet (fun e=>e^2*f e) 0 0:=by simpa using rightJet_mul E2 hf
  have J:RightJet (fun e=>jointStageA s da e (f e)-e^2*f e) (jLo s+v) (da+d):=by
    simpa using rightJet_sub (rightJet_jointA s da hf) Small
  have A:=rightJet_affine (jLo s) da
  have lt0:∀ᶠ e in 𝓝[>] (0:ℝ),e^2*f e<jLo s+e*da:=
    Small.1.eventually_lt A.1 a0
  have Eq:∀ᶠ e in 𝓝[>] (0:ℝ),
    jointStageA s da e (f e)-e^2*f e=jointStageARare s da e (f e):=by
    filter_upwards [lt0,self_mem_nhdsWithin] with e h he
    have ep:0<e:=he
    have ee:0<e^2:=sq_pos_of_pos ep
    have K:f e≤(jLo s+e*da)/e^2:=(le_div_iff₀ ee).mpr (by nlinarith only [h])
    rw [jointStageARare,if_neg (ne_of_gt ep),max_eq_left K,jointStageA]
    field_simp [ne_of_gt ep]
    <;> ring
  refine ⟨J.1.congr' Eq,J.2.congr' ?_⟩
  filter_upwards [Eq] with e h
  change ((jointStageA s da e (f e)-e^2*f e)-(jLo s+v))/e=(jointStageARare s da e (f e)-(jLo s+v))/e
  rw [h]

theorem joint_fourth_mixture_stage {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P)(hp:0<∫ w,X w ∂P)
    (e t:ℝ)(ht:0≤t):
    let m:=∫ w,X w ∂P
    let g:=fun t=>fourthExcess P X t/m
    jointStageD g e t=(1-e/m)*max 0 t+(e/m)*integralStage P X t:=by
  dsimp [jointStageD]
  rw [max_eq_right ht,fourth_excess_stage P X ix]
  ring

#print axioms rightJet_jointARare
#print axioms joint_fourth_mixture_stage
end
end OrderValue
