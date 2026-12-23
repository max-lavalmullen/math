import MathProofs.OrderValueRareJointRatio
namespace OrderValue
open Filter Set Topology MeasureTheory
noncomputable section

theorem fourth_joint_rare_ratio_sharp_witness:
    let s:=Real.sqrt (102:ℝ)
    let a:=jLo s
    let da:ℝ:= -a/2
    let dl:ℝ:=(1-a)/2
    let dc:ℝ:= -a/4
    let dq:ℝ:=0
    let g:=fun t:ℝ=>max (1-t/(a/2)) 0
    let H:=fun e=>h4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e)
    let R:=fun e=>r4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e)
    Tendsto (fun e=>(H e/R e-jointRho)/e) (𝓝[>] (0:ℝ)) (𝓝 (jointMargin/jointR0)):=by
  let s:=Real.sqrt (102:ℝ)
  let a:=jLo s
  have hr:s^2=102:=Real.sq_sqrt (by norm_num)
  have s0:0≤s:=Real.sqrt_nonneg _
  have sup:s<11:=by
    by_contra! h
    nlinarith only [hr,s0,h,mul_nonneg s0 (show 0≤s-11 by linarith)]
  have ap:0<a:=by dsimp [a,jLo];linarith
  let P:Measure Unit:=Measure.dirac ()
  have inst:IsProbabilityMeasure P:=Measure.dirac.isProbabilityMeasure
  have hp:0<∫ _ : Unit,a/2 ∂P:=by rw [integral_const,measureReal_univ_eq_one,one_smul];positivity
  have W:=fourth_joint_witness_is_sure P a ap
  obtain ⟨C,V,A,N,Z⟩:=fourth_normalized_excess_properties P (fun _=>a/2) (integrable_const _) (Eventually.of_forall (fun _=>by positivity)) hp
  rw [W] at C V A N Z
  have hR:=fourth_joint_rare_ratio_limit _ C Z A (fun t _=>N t) V (-a/2) ((1-a)/2) (-a/4) 0
  exact fourth_joint_ratio_from_gap hR fourth_joint_rare_right_gap_sharp_witness
#print axioms fourth_joint_rare_ratio_sharp_witness
end
end OrderValue
