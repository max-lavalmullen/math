import MathProofs.OrderValueSpreadJetStage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace OrderValue
open Filter Set Topology MeasureTheory
noncomputable section

theorem fourth_excess_atTop_zero {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P):
    Tendsto (fourthExcess P X) atTop (𝓝 0):=by
  have K:Tendsto (fun t:ℝ=>∫ w,max (X w-t) 0 ∂P) atTop (𝓝 (∫ _ : Ω,(0:ℝ) ∂P)):=by
    refine tendsto_integral_filter_of_dominated_convergence (fun w=>‖X w‖) ?_ ?_ ix.norm ?_
    · exact Eventually.of_forall (fun t=>(integrable_stage_max P (ix.sub (integrable_const t)) 0).aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      filter_upwards with w
      change ‖max (X w-t) 0‖≤‖X w‖
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0≤max (X w-t) 0 from le_max_right _ _)]
      exact max_le (by linarith [le_abs_self (X w)]) (abs_nonneg _)
    · filter_upwards with w
      apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0)).congr'
      filter_upwards [eventually_ge_atTop (X w)] with t ht
      rw [max_eq_right (sub_nonpos.mpr ht)]

  simpa [fourthExcess] using K

theorem spread_profile_left_tail {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P):
    Tendsto (integralStage P X) atBot (𝓝 (∫ w,X w ∂P)):=by
  have E:integralStage P X=fun t=>(∫ w,X w ∂P)+fourthExcess P (fun w=> -X w) (-t):=by
    funext t
    unfold integralStage fourthExcess
    have I:Integrable (fun w=>max (-X w - -t) 0) P:=integrable_stage_max P (ix.neg.sub (integrable_const (-t))) 0
    rw [←integral_add ix I]
    apply integral_congr_ae
    filter_upwards with w
    rcases le_total (X w) t with h|h
    · rw [max_eq_right h,max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h,max_eq_right (by linarith)]
      ring
  rw [E]
  simpa using ((fourth_excess_atTop_zero P (fun w=> -X w) ix.neg).comp tendsto_neg_atBot_atTop).const_add (∫ w,X w ∂P)

theorem spread_profile_right_tail {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P):
    Tendsto (fun t=>integralStage P X t-t) atTop (𝓝 0):=by
  apply (fourth_excess_atTop_zero P X ix).congr
  intro t
  rw [fourth_excess_stage P X ix]
  ring

theorem spread_profile_general {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P):
    let p:=integralStage P X
    let m:=∫ w,X w ∂P
    Continuous p ∧ Tendsto p atBot (𝓝 m) ∧ Tendsto (fun t=>p t-t) atTop (𝓝 0) ∧
       (∀ t,m≤p t) ∧ (∀ t,t≤p t):=by
  have E:integralStage P X=fun t=>t+fourthExcess P X t:=by
    funext t
    exact fourth_excess_stage P X ix t
  refine ⟨?_,spread_profile_left_tail P X ix,spread_profile_right_tail P X ix,?_,?_⟩
  · rw [E];exact continuous_id.add (fourth_excess_continuous P X ix)
  · intro t
    unfold integralStage
    exact integral_mono ix (integrable_stage_max P ix t) fun w=>le_max_left _ _
  · intro t
    unfold integralStage
    calc
      t = ∫ _ : Ω,t ∂P :=by rw [integral_const,measureReal_univ_eq_one,one_smul]
      _ ≤ _ := integral_mono (integrable_const _) (integrable_stage_max P ix t) fun w=>le_max_right _ _

/-- An isolated lower strike sees the left tail of the random-shift profile. -/
theorem rightJet_tail_spread_left {p f:ℝ→ℝ}{x m v d:ℝ}
    (tail:Tendsto p atBot (𝓝 m))(hf:RightJet f v d)(lt:v<x):
    RightJet (fun e=>spreadStage x p e (f e)) x m:=by
  have L:Tendsto (fun e=>(f e-x)/e) (𝓝[>] (0:ℝ)) atBot:=by
    apply tendsto_atBot.2
    intro K
    have H:=hf.1.eventually_lt (rightJet_affine x K).1 lt
    filter_upwards [H,self_mem_nhdsWithin] with e he ep
    have hp:0<e:=ep
    exact (div_le_iff₀ hp).mpr (by linarith only [he])
  have C:=tail.comp L
  have E:Tendsto (fun e:ℝ=>e) (𝓝[>] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have W:Tendsto (fun e=>x+e*p ((f e-x)/e)) (𝓝[>] (0:ℝ)) (𝓝 x):=by
    simpa using (E.mul C).const_add x
  refine ⟨W.congr' ?_,C.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with e he
    have ep:0<e:=he
    rw [spreadStage,if_neg (ne_of_gt ep)]
  · filter_upwards [self_mem_nhdsWithin] with e he
    have ep:0<e:=he
    rw [spreadStage,if_neg (ne_of_gt ep)]
    field_simp [ne_of_gt ep]
    <;> ring

/-- An isolated upper strike sees the vanishing right-tail excess. -/
theorem rightJet_tail_spread_right {p f:ℝ→ℝ}{x v d:ℝ}
    (tail:Tendsto (fun t=>p t-t) atTop (𝓝 0))(hf:RightJet f v d)(lt:x<v):
    RightJet (fun e=>spreadStage x p e (f e)) v d:=by
  have L:Tendsto (fun e=>(f e-x)/e) (𝓝[>] (0:ℝ)) atTop:=by
    apply tendsto_atTop.2
    intro K
    have H:=(rightJet_affine x K).1.eventually_lt hf.1 lt
    filter_upwards [H,self_mem_nhdsWithin] with e he ep
    have hp:0<e:=ep
    exact (le_div_iff₀ hp).mpr (by linarith only [he])
  have C:=tail.comp L
  have E:Tendsto (fun e:ℝ=>e) (𝓝[>] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have W:Tendsto (fun e=>f e+e*(p ((f e-x)/e)-(f e-x)/e)) (𝓝[>] (0:ℝ)) (𝓝 v):=by
    simpa using hf.1.add (E.mul C)
  have D:Tendsto (fun e=>(f e-v)/e+(p ((f e-x)/e)-(f e-x)/e)) (𝓝[>] (0:ℝ)) (𝓝 d):=by
    simpa using hf.2.add C
  have eq:∀ᶠ e in 𝓝[>] (0:ℝ), f e+e*(p ((f e-x)/e)-(f e-x)/e)=spreadStage x p e (f e):=by
    filter_upwards [self_mem_nhdsWithin] with e he
    have ep:0<e:=he
    rw [spreadStage,if_neg (ne_of_gt ep)]
    field_simp [ne_of_gt ep]
    <;> ring
  refine ⟨W.congr' eq,D.congr' ?_⟩
  filter_upwards [eq,self_mem_nhdsWithin] with e h he
  have ep:0<e:=he
  rw [←h]
  field_simp [ne_of_gt ep]
  <;> ring

/-- Clipping a shifted payoff to zero has no effect on a nonnegative
continuation threshold, so shifts may be arbitrary integrable signed laws. -/
theorem clipped_spread_stage_actual {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (Z:Ω→ℝ)(iz:Integrable Z P)(x e t:ℝ)(he:0<e)(ht:0≤t):
    spreadStage x (integralStage P Z) e t=
      integralStage P (fun w=>max (x+e*Z w) 0) t:=by
  rw [spread_stage_actual P Z iz x e t he]
  unfold integralStage
  apply integral_congr_ae
  filter_upwards with w
  rw [max_assoc,max_eq_right ht]

#print axioms fourth_excess_atTop_zero
#print axioms spread_profile_general
#print axioms rightJet_tail_spread_left
#print axioms rightJet_tail_spread_right
#print axioms clipped_spread_stage_actual
end
end OrderValue
