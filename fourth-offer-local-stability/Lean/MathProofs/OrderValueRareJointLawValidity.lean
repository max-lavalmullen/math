import MathProofs.OrderValueRareJointJetActual
import MathProofs.OrderValueJointRareStage
namespace OrderValue
open Filter Set Topology MeasureTheory
noncomputable section

theorem fourth_joint_eventual_parameters (m:ℝ)(hm:0<m)(da dl dc dq:ℝ):
    let s:=Real.sqrt (102:ℝ)
    ∀ᶠ e in 𝓝[>] (0:ℝ), 0<e ∧ e<1 ∧ e<m ∧
      0<jLo s+e*da ∧ 0<jLo s+e*dl ∧
      jLo s+e*dl<jHi s+e*dc ∧
      0<jQ s+e*dq ∧ jQ s+e*dq<1 :=by
  let s:=Real.sqrt (102:ℝ)
  have hr:s^2=102:=Real.sq_sqrt (by norm_num)
  have s0:0≤s:=Real.sqrt_nonneg _
  have sl:(10:ℝ)<s:=by
    by_contra! h
    nlinarith only [hr,s0,h,mul_nonneg s0 (show 0≤10-s by linarith)]
  have su:s<11:=by
    by_contra! h
    nlinarith only [hr,s0,h,mul_nonneg s0 (show 0≤s-11 by linarith)]
  have low:0<jLo s:=by unfold jLo;linarith
  have high:jLo s<jHi s:=by unfold jLo jHi;linarith
  have q0:0<jQ s:=by unfold jQ;linarith
  have q1:jQ s<1:=by unfold jQ;linarith
  have E: Tendsto (fun e:ℝ=>e) (𝓝[>] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have E1:=E.eventually_lt_const (show (0:ℝ)<1 by norm_num)
  have EM:=E.eventually_lt_const hm
  have A:=(rightJet_affine (jLo s) da).1
  have B:=(rightJet_affine (jLo s) dl).1
  have C:=(rightJet_affine (jHi s) dc).1
  have Q:=(rightJet_affine (jQ s) dq).1
  filter_upwards [self_mem_nhdsWithin,E1,EM,A.eventually_const_lt low,B.eventually_const_lt low,
    B.eventually_lt C high,Q.eventually_const_lt q0,Q.eventually_lt_const q1] with e he h1 h2 h3 h4 h5 h6 h7
  exact ⟨he,h1,h2,h3,h4,h5,h6,h7⟩

/-- All four stages at sufficiently small positive epsilon are convex mixtures
of ordinary payoff stages. In particular every DP threshold is nonnegative. -/
theorem fourth_joint_rare_valid_stages {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P)(nx:∀ᵐ w ∂P,0≤X w)
    (hp:0<∫ w,X w ∂P)(da dl dc dq:ℝ):
    let s:=Real.sqrt (102:ℝ)
    let m:=∫ w,X w ∂P
    let g:=fun t=>fourthExcess P X t/m
    ∀ᶠ e in 𝓝[>] (0:ℝ),
    0<e^2 ∧ e^2<1 ∧ 0<e/m ∧ e/m<1 ∧
    0<(jLo s+e*da)/e^2 ∧ 0<jLo s+e*dl ∧ jLo s+e*dl<jHi s+e*dc ∧
    0<jQ s+e*dq ∧ jQ s+e*dq<1 ∧
    (∀ t,0≤t→jointStageARare s da e t=e^2*max ((jLo s+e*da)/e^2) t+(1-e^2)*max 0 t) ∧
    (∀ t,0≤t→jointStageD g e t=(1-e/m)*max 0 t+(e/m)*integralStage P X t) ∧
    (∀ t,0≤t→t≤jointStageARare s da e t ∧ t≤jointStageB s dl dc dq e t ∧
      t≤jointStageC e t ∧ t≤jointStageD g e t) :=by
  obtain ⟨_,_,_,N,_⟩:=fourth_normalized_excess_properties P X ix nx hp
  filter_upwards [fourth_joint_eventual_parameters _ hp da dl dc dq] with e he
  rcases he with ⟨ep,e1,em,ap,lp,lh,qp,q1⟩
  have ee:0<e^2:=sq_pos_of_pos ep
  have ee1:e^2<1:=by nlinarith [mul_pos ep (sub_pos.mpr e1)]
  refine ⟨ee,ee1,div_pos ep hp,(div_lt_one hp).mpr em,div_pos ap ee,lp,lh,qp,q1,?_,?_,?_⟩
  · intro t ht
    rw [jointStageARare,if_neg (ne_of_gt ep),max_eq_right ht]
  · exact fun t ht=>joint_fourth_mixture_stage P X ix hp e t ht
  · intro t ht
    have a:=mul_le_mul_of_nonneg_left (le_max_right ((jLo (Real.sqrt 102)+e*da)/e^2) t) ee.le
    have b:=mul_le_mul_of_nonneg_left (le_max_right (jLo (Real.sqrt 102)+e*dl) t) (sub_nonneg.mpr q1.le)
    have c:=mul_le_mul_of_nonneg_left (le_max_right (jHi (Real.sqrt 102)+e*dc) t) qp.le
    refine ⟨?_,?_,le_max_right _ _,?_⟩
    · rw [jointStageARare,if_neg (ne_of_gt ep)]
      linarith only [a]
    · unfold jointStageB
      linarith only [b,c]
    · unfold jointStageD
      exact le_add_of_nonneg_right (mul_nonneg ep.le (N t))

#print axioms fourth_joint_eventual_parameters
#print axioms fourth_joint_rare_valid_stages
end
end OrderValue
