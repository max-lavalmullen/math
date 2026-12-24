import MathProofs.OrderValueRareJointRatioLimit
import MathProofs.OrderValueRareJointLawValidity
import MathProofs.OrderValueRareJointJetWitness
namespace OrderValue
open Filter Set Topology MeasureTheory
noncomputable section

def jointR0 : ℝ := 391/77-57/154*Real.sqrt 102
def jointRho : ℝ := (267+4*Real.sqrt 102)/321
def jointMargin : ℝ := (27-2*Real.sqrt 102)/321

theorem jointR0_pos : 0<jointR0 :=by
  have hr:(Real.sqrt (102:ℝ))^2=102:=Real.sq_sqrt (by norm_num)
  have s0:=Real.sqrt_nonneg (102:ℝ)
  have su:Real.sqrt (102:ℝ)<11:=by
    by_contra! h
    nlinarith only [hr,s0,h,mul_nonneg s0 (show 0≤Real.sqrt (102:ℝ)-11 by linarith)]
  unfold jointR0
  linarith

theorem fourth_joint_ratio_from_gap {H R:ℝ→ℝ}{d:ℝ}
    (hR:Tendsto R (𝓝[>] (0:ℝ)) (𝓝 jointR0))
    (hG:Tendsto (fun e=>(H e-jointRho*R e)/e) (𝓝[>] (0:ℝ)) (𝓝 d)):
    Tendsto (fun e=>(H e/R e-jointRho)/e) (𝓝[>] (0:ℝ)) (𝓝 (d/jointR0)):=by
  apply (hG.div hR (ne_of_gt jointR0_pos)).congr'
  filter_upwards [hR.eventually_const_lt jointR0_pos] with e h
  field_simp [ne_of_gt h] <;> ring

theorem fourth_joint_rare_ratio_actual {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P)(nx:∀ᵐ w ∂P,0≤X w)
    (hp:0<∫ w,X w ∂P)(da dl dc dq:ℝ):
    let s:=Real.sqrt (102:ℝ)
    let g:=fun t=>fourthExcess P X t/(∫ w,X w ∂P)
    let H:=fun e=>h4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e)
    let R:=fun e=>r4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e)
    ∃ b:ℝ,jointMargin/jointR0≤b ∧
      Tendsto (fun e=>(H e/R e-jointRho)/e) (𝓝[>] (0:ℝ)) (𝓝 b) ∧
      (∀ᶠ e in 𝓝[>] (0:ℝ),0<R e ∧ jointRho<H e/R e) :=by
  let s:=Real.sqrt (102:ℝ)
  let g:=fun t=>fourthExcess P X t/(∫ w,X w ∂P)
  let H:=fun e=>h4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e)
  let R:=fun e=>r4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e)
  obtain ⟨C,V,A,N,Z⟩:=fourth_normalized_excess_properties P X ix nx hp
  have hR:Tendsto R (𝓝[>] (0:ℝ)) (𝓝 jointR0):=fourth_joint_rare_ratio_limit g C Z A (fun t _=>N t) V da dl dc dq
  obtain ⟨d,hd,hG⟩:=fourth_joint_rare_right_gap_actual P X ix nx hp da dl dc dq
  have hG':Tendsto (fun e=>(H e-jointRho*R e)/e) (𝓝[>] (0:ℝ)) (𝓝 d):=hG
  refine ⟨d/jointR0,div_le_div_of_nonneg_right hd jointR0_pos.le,fourth_joint_ratio_from_gap hR hG',?_⟩
  filter_upwards [hR.eventually_const_lt jointR0_pos,fourth_joint_rare_eventually_strict P X ix nx hp da dl dc dq] with e h h'
  exact ⟨h,(lt_div_iff₀ h).mpr h'⟩

/-- The sharp witness's normalized stop-loss is that of a sure positive payoff. -/
theorem fourth_joint_witness_is_sure {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (a:ℝ)(ha:0<a):
    (fun t=>fourthExcess P (fun _=>a/2) t/(∫ _ : Ω,a/2 ∂P)) =
      (fun t:ℝ=>max (1-t/(a/2)) 0):=by
  funext t
  unfold fourthExcess
  simp only [integral_const,measureReal_univ_eq_one,one_smul]
  rw [←max_div_div_right (show 0≤a/2 by positivity)]
  simp only [zero_div]
  congr 1
  field_simp
  <;> ring

#print axioms fourth_joint_ratio_from_gap
#print axioms fourth_joint_rare_ratio_actual
#print axioms fourth_joint_witness_is_sure
end
end OrderValue
