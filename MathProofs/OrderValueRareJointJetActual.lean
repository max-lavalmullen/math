import MathProofs.OrderValueRareJointJetFinal
import MathProofs.OrderValueJointExcess
namespace OrderValue
open Filter Set Topology MeasureTheory
noncomputable section

theorem fourth_joint_rare_right_gap_actual {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P)(nx:∀ᵐ w ∂P,0≤X w)
    (hp:0<∫ w,X w ∂P)(da dl dc dq:ℝ):
    let s:=Real.sqrt (102:ℝ)
    let g:=fun t=>fourthExcess P X t/(∫ w,X w ∂P)
    ∃ d:ℝ,(27-2*s)/321≤d ∧
      Tendsto (fun e=>(h4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e)
        -(267+4*s)/321*r4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e))/e)
        (𝓝[>] (0:ℝ)) (𝓝 d):=by
  obtain ⟨C,V,A,N,Z⟩:=fourth_normalized_excess_properties P X ix nx hp
  exact fourth_joint_rare_right_gap _ C Z A (fun t _=>N t) V da dl dc dq

theorem fourth_joint_rare_eventually_strict {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P)(nx:∀ᵐ w ∂P,0≤X w)
    (hp:0<∫ w,X w ∂P)(da dl dc dq:ℝ):
    let s:=Real.sqrt (102:ℝ)
    let g:=fun t=>fourthExcess P X t/(∫ w,X w ∂P)
    ∀ᶠ e in 𝓝[>] (0:ℝ),
    (267+4*s)/321*r4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e) <
      h4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e) :=by
  let s:=Real.sqrt (102:ℝ)
  let g:=fun t=>fourthExcess P X t/(∫ w,X w ∂P)
  obtain ⟨d,hd,H⟩:=fourth_joint_rare_right_gap_actual P X ix nx hp da dl dc dq
  have hr:s^2=102:=Real.sq_sqrt (by norm_num)
  have s0:0≤s:=Real.sqrt_nonneg _
  have sup:s<13:=by
    by_contra! h
    nlinarith only [hr,h,s0,mul_nonneg s0 (show 0≤s-13 by linarith)]
  have cp:0<(27-2*s)/321:=by linarith
  have dp:0<d:=lt_of_lt_of_le cp hd
  have E:=H.eventually_const_lt dp
  change ∀ᶠ e in 𝓝[>] (0:ℝ), _
  filter_upwards [E,self_mem_nhdsWithin] with e he ep
  have ep0:0<e:=ep
  have G:0<h4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e)-
      (267+4*s)/321*r4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e) :=
    (div_pos_iff_of_pos_right ep0).mp he
  linarith

#print axioms fourth_joint_rare_right_gap_actual
#print axioms fourth_joint_rare_eventually_strict
end
end OrderValue
