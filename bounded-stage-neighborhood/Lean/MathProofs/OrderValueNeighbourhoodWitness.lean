import MathProofs.OrderValueBaseGuards
import MathProofs.OrderValueUniformSharpWitness
namespace OrderValue
open Set Filter Topology
noncomputable section

/-- An explicit finite rare-spike family lies in the bounded stage
neighborhood and attains the prior sharp uniform slope. -/
theorem witness_bounded_stage_neighborhood:
    let s:=Real.sqrt (102:ℝ)
    let a:=jLo s
    let da:ℝ:= -a/2
    let dl:ℝ:=(1-a)/2
    let dc:ℝ:= -a/4
    let A:=lowShiftMixA s da (fun e=>e^2) (fun u=>max 0 u) (fun _=>0) 0
    let B:=spreadMixB s 0 (fun t=>max dl t) (fun t=>max dc t) (fun _=>0) 0
    let C:=spreadMixC (fun t=>max 0 t) (fun _=>0) 0
    ∀ᶠ e in 𝓝[>] (0:ℝ),∀ t∈Icc (0:ℝ) 5,
      |A e t-baseA s t|≤6*e ∧ |B e t-baseB s t|≤6*e ∧ |C e t-baseC t|≤6*e:=by
  let s:=Real.sqrt (102:ℝ)
  let a:=jLo s
  let da:ℝ:= -a/2
  let dl:ℝ:=(1-a)/2
  let dc:ℝ:= -a/4
  obtain ⟨hr,sl,su⟩:=base_sqrt_bounds
  have facts:=sharp_base_facts s sl su
  have ap:0<a:=by dsimp [a];linarith only [facts.aLo]
  have A1:a<1:=by dsimp [a];linarith only [facts.aHi]
  have daB:|da|≤1:=by dsimp [da];rw [abs_of_nonpos (by linarith)];linarith
  have dlB:|dl|≤1:=by dsimp [dl];rw [abs_of_nonneg (by linarith)];linarith
  have dcB:|dc|≤1:=by dsimp [dc];rw [abs_of_nonpos (by linarith)];linarith
  have q0:0≤jQ s:=by linarith only [facts.qLo]
  have q1:jQ s≤1:=by linarith only [facts.qHi]
  have E:Tendsto (fun e:ℝ=>e) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have P:Tendsto (fun e:ℝ=>e^2*5) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa using (E.pow 2).mul_const 5
  have Q:Tendsto (fun e:ℝ=>a+e*da) (𝓝[>] (0:ℝ)) (𝓝 a):=by simpa using (E.mul_const da).const_add a
  filter_upwards [self_mem_nhdsWithin,E.eventually_lt_const (show (0:ℝ)<1 by norm_num),P.eventually_lt Q ap] with e he e1 rare t ht
  have ep:0<e:=he
  have R:e^2*t≤a+e*da:=(mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)).trans rare.le
  have en:e^2≠0:=pow_ne_zero _ ep.ne'
  refine ⟨?_,?_,?_⟩
  · have H:=low_shift_zero_rate s da e t (fun e=>e^2) (fun _=>0) 0 ep ht.1
    rw [H]
    unfold rateMixA mixStage rareRateStage baseA
    rw [if_neg en,max_eq_left ((le_div_iff₀ (sq_pos_of_pos ep)).mpr (by simpa only [mul_comm t] using R)),max_eq_right ht.1]
    simp only [zero_mul,add_zero,mul_zero]
    have Q:e^2*((a+e*da)/e^2)=a+e*da:=by field_simp
    change |e^2*((a+e*da)/e^2)+(1-e^2)*t-(a+t)|≤6*e
    rw [Q,show a+e*da+(1-e^2)*t-(a+t)=e*da-e^2*t by ring]
    have B:=abs_sub_le (e*da) 0 (e^2*t)
    simp only [sub_zero,zero_sub,abs_neg] at B
    rw [abs_mul,abs_of_pos ep,abs_of_nonneg (mul_nonneg (sq_nonneg _) ht.1)] at B
    have H1:e*|da|≤e:=by nlinarith only [mul_le_mul_of_nonneg_left daB ep.le]
    have H2:e^2*t≤5*e:=by nlinarith only [mul_le_mul_of_nonneg_left ht.2 (sq_nonneg e),mul_nonneg ep.le (sub_nonneg.mpr e1.le)]
    linarith only [B,H1,H2]
  · unfold spreadMixB mixStage spreadStageB baseB
    simp only [mul_zero,add_zero,zero_mul]
    rw [spread_max_actual _ _ _ _ ep,spread_max_actual _ _ _ _ ep]
    have L:|max (jLo s+e*dl) t-max (jLo s) t|≤e:=by
      have H:=abs_max_sub_max_le_abs (jLo s+e*dl) (jLo s) t
      rw [show jLo s+e*dl-jLo s=e*dl by ring,abs_mul,abs_of_pos ep] at H
      exact H.trans (by nlinarith only [mul_le_mul_of_nonneg_left dlB ep.le])
    have R:|max (jHi s+e*dc) t-max (jHi s) t|≤e:=by
      have H:=abs_max_sub_max_le_abs (jHi s+e*dc) (jHi s) t
      rw [show jHi s+e*dc-jHi s=e*dc by ring,abs_mul,abs_of_pos ep] at H
      exact H.trans (by nlinarith only [mul_le_mul_of_nonneg_left dcB ep.le])
    have EQ:(1-jQ s)*max (jLo s+e*dl) t+jQ s*max (jHi s+e*dc) t-
      ((1-jQ s)*max (jLo s) t+jQ s*max (jHi s) t)=(1-jQ s)*(max (jLo s+e*dl) t-max (jLo s) t)+jQ s*(max (jHi s+e*dc) t-max (jHi s) t):=by ring
    rw [EQ]
    have T:=abs_add_le ((1-jQ s)*(max (jLo s+e*dl) t-max (jLo s) t)) (jQ s*(max (jHi s+e*dc) t-max (jHi s) t))
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr q1),abs_of_nonneg q0] at T
    nlinarith only [T,mul_le_mul_of_nonneg_left L (sub_nonneg.mpr q1),mul_le_mul_of_nonneg_left R q0,ep]
  · unfold spreadMixC mixStage baseC
    simp only [zero_mul,mul_zero,add_zero]
    rw [spread_max_actual _ _ _ _ ep]
    simp [ep.le]
    all_goals positivity

#print axioms witness_bounded_stage_neighborhood
end
end OrderValue
