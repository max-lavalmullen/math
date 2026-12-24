import MathProofs.OrderValueMixtureJetStage
namespace OrderValue
open Filter Set Topology MeasureTheory
noncomputable section

/-- An abstract stage for a bounded random shift of a payoff atom. -/
def spreadStage (x:ℝ)(p:ℝ→ℝ)(e t:ℝ):ℝ:=
  if e=0 then max x t else x+e*p ((t-x)/e)

def spreadStageB (s dq:ℝ)(pL pC:ℝ→ℝ)(e t:ℝ):ℝ:=
  (1-(jQ s+e*dq))*spreadStage (jLo s) pL e t+
    (jQ s+e*dq)*spreadStage (jHi s) pC e t

def spreadMixB (s dq:ℝ)(pL pC u:ℝ→ℝ)(lam:ℝ):ℝ→ℝ→ℝ:=
  mixStage (spreadStageB s dq pL pC) u lam

def spreadMixC (pH u:ℝ→ℝ)(lam:ℝ):ℝ→ℝ→ℝ:=
  mixStage (spreadStage 1 pH) u lam

theorem rightJet_spread_left {p f:ℝ→ℝ}{x m K v d:ℝ}
    (tail:∀ t,t≤ -K→p t=m)(hf:RightJet f v d)(lt:v<x):
    RightJet (fun e=>spreadStage x p e (f e)) x m:=by
  have E:=hf.1.eventually_lt (rightJet_affine x (-K)).1 lt
  have eq:∀ᶠ e in 𝓝[>] (0:ℝ), x+e*m=spreadStage x p e (f e):=by
    filter_upwards [E,self_mem_nhdsWithin] with e h he
    have ep:0<e:=he
    have hx:(f e-x)/e ≤ -K:=(div_le_iff₀ ep).mpr (by linarith only [h])
    rw [spreadStage,if_neg (ne_of_gt ep),tail _ hx]
  have J:= rightJet_affine x m
  refine ⟨J.1.congr' eq,J.2.congr' ?_⟩
  filter_upwards [eq] with e h
  rw [←h]

theorem rightJet_spread_right {p f:ℝ→ℝ}{x K v d:ℝ}
    (tail:∀ t,K≤t→p t=t)(hf:RightJet f v d)(lt:x<v):
    RightJet (fun e=>spreadStage x p e (f e)) v d:=by
  have E:=(rightJet_affine x K).1.eventually_lt hf.1 lt
  have eq:∀ᶠ e in 𝓝[>] (0:ℝ), f e=spreadStage x p e (f e):=by
    filter_upwards [E,self_mem_nhdsWithin] with e h he
    have ep:0<e:=he
    have hx:K≤(f e-x)/e:=(le_div_iff₀ ep).mpr (by linarith only [h])
    rw [spreadStage,if_neg (ne_of_gt ep),tail _ hx]
    field_simp [ne_of_gt ep]
    <;> ring
  refine ⟨hf.1.congr' eq,hf.2.congr' ?_⟩
  filter_upwards [eq] with e h
  rw [←h]

theorem rightJet_spread_tie {p f:ℝ→ℝ}{x d:ℝ}
    (cp:Continuous p)(hf:RightJet f x d):
    RightJet (fun e=>spreadStage x p e (f e)) x (p d):=by
  have C:Tendsto (fun e=>p ((f e-x)/e)) (𝓝[>] (0:ℝ)) (𝓝 (p d)):=
    cp.continuousAt.tendsto.comp hf.2
  have E:Tendsto (fun e:ℝ=>e) (𝓝[>] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have L:Tendsto (fun e=>x+e*p ((f e-x)/e)) (𝓝[>] (0:ℝ)) (𝓝 x):=by
    simpa using (E.mul C).const_add x
  refine ⟨L.congr' ?_,C.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with e he
    have ep:0<e:=he
    rw [spreadStage,if_neg (ne_of_gt ep)]
  · filter_upwards [self_mem_nhdsWithin] with e he
    have ep:0<e:=he
    rw [spreadStage,if_neg (ne_of_gt ep)]
    field_simp [ne_of_gt ep]
    <;> ring

theorem rightJet_spreadB {f pL pC:ℝ→ℝ}{x y dx dy:ℝ}(s dq:ℝ)
    (hl:RightJet (fun e=>spreadStage (jLo s) pL e (f e)) x dx)
    (hc:RightJet (fun e=>spreadStage (jHi s) pC e (f e)) y dy):
    RightJet (fun e=>spreadStageB s dq pL pC e (f e))
      ((1-jQ s)*x+jQ s*y)
      ((-dq)*x+(1-jQ s)*dx+dq*y+jQ s*dy):=by
  have P:=rightJet_affine (jQ s) dq
  have Q:=rightJet_sub (rightJet_const 1) P
  have R:=rightJet_add (rightJet_mul Q hl) (rightJet_mul P hc)
  simpa only [zero_sub,add_assoc] using R

/-- A bounded real-valued shift (not necessarily nonnegative) yields the
two exact tails and both Jensen/epigraph bounds of the spread profile. -/
theorem spread_profile_properties {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (Z:Ω→ℝ)(iz:Integrable Z P)(K:ℝ)(hz:∀ᵐ w ∂P,|Z w|≤K):
    let p:=integralStage P Z
    let m:=∫ w,Z w ∂P
    Continuous p ∧ (∀ t,t≤ -K→p t=m) ∧ (∀ t,K≤t→p t=t) ∧
       (∀ t,m≤p t) ∧ (∀ t,t≤p t):=by
  have E:integralStage P Z=fun t=>t+fourthExcess P Z t:=by
    funext t
    exact fourth_excess_stage P Z iz t
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [E];exact continuous_id.add (fourth_excess_continuous P Z iz)
  · intro t h
    unfold integralStage
    apply integral_congr_ae
    filter_upwards [hz] with w hw
    exact max_eq_left (le_trans h (by linarith [neg_abs_le (Z w)]))
  · intro t h
    unfold integralStage
    calc
      _ = ∫ _ : Ω,t ∂P :=by
        apply integral_congr_ae
        filter_upwards [hz] with w hw
        exact max_eq_right (le_trans (le_trans (le_abs_self _) hw) h)
      _=t:=by rw [integral_const,measureReal_univ_eq_one,one_smul]
  · intro t
    unfold integralStage
    exact integral_mono iz (integrable_stage_max P iz t) fun w=>le_max_left _ _
  · intro t
    unfold integralStage
    calc
      t = ∫ _ : Ω,t ∂P :=by rw [integral_const,measureReal_univ_eq_one,one_smul]
      _ ≤ _ := integral_mono (integrable_const _) (integrable_stage_max P iz t) fun w=>le_max_right _ _

theorem spread_stage_actual {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (Z:Ω→ℝ)(iz:Integrable Z P)(x e t:ℝ)(he:0<e):
    spreadStage x (integralStage P Z) e t=integralStage P (fun w=>x+e*Z w) t:=by
  rw [spreadStage,if_neg (ne_of_gt he)]
  unfold integralStage
  have I:Integrable (fun w=>max (Z w) ((t-x)/e)) P:=integrable_stage_max P iz _
  calc
    _ = (∫ _ : Ω,x ∂P)+(∫ w,e*max (Z w) ((t-x)/e) ∂P) :=by
      rw [integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul]
    _ = ∫ w,x+e*max (Z w) ((t-x)/e) ∂P :=
      (integral_add (integrable_const x) (I.const_mul e)).symm
    _ = _ :=by
      apply integral_congr_ae
      filter_upwards with w
      have U:x+e*max (Z w) ((t-x)/e)=max (x+e*Z w) (x+e*((t-x)/e)):=by
        rcases le_total (Z w) ((t-x)/e) with h|h
        · rw [max_eq_right h,max_eq_right (by gcongr)]
        · rw [max_eq_left h,max_eq_left (by gcongr)]
      rw [U]
      congr 1
      field_simp [ne_of_gt he]
      <;> ring

#print axioms rightJet_spread_left
#print axioms rightJet_spread_right
#print axioms rightJet_spread_tie
#print axioms rightJet_spreadB
#print axioms spread_profile_properties
#print axioms spread_stage_actual
end
end OrderValue
