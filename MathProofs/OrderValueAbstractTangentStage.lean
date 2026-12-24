import MathProofs.OrderValueUniformStageValidity
namespace OrderValue
noncomputable section

/-- A scaled excess profile may include a constant escaped mean. This
does not compromise nonexpansiveness of its first-order mixture. -/
theorem scaled_excess_lip (U:ℝ→ℝ)(lam:ℝ)(l0:0≤lam)(aU:Antitone U)
    (sU:∀ x y:ℝ,x≤y→U x-U y≤lam*(y-x)):
    ∀ x y,|(lam*x+U x)-(lam*y+U y)|≤lam*|x-y|:=by
  intro x y
  wlog hxy:x≤y generalizing x y
  · rw [abs_sub_comm (lam*x+U x),abs_sub_comm x]
    exact this y x (le_of_not_ge hxy)
  have H:=sU x y hxy
  have K:=aU hxy
  have Z:0≤(lam*y+U y)-(lam*x+U x):=by linarith only [H]
  rw [abs_of_nonpos (by linarith only [Z] : lam*x+U x-(lam*y+U y)≤0),abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub,neg_sub]
  linarith only [K]

theorem abstract_mix_stage_lip (F:ℝ→ℝ→ℝ)(U:ℝ→ℝ)(lam e:ℝ)
    (hF:StageLip (F e))(ep:0≤e)(l0:0≤lam)(l1:e*lam≤1)(aU:Antitone U)
    (sU:∀ x y:ℝ,x≤y→U x-U y≤lam*(y-x)):
    StageLip (mixStage F U lam e):=by
  intro x y
  have Eq:mixStage F U lam e x-mixStage F U lam e y=
      (1-e*lam)*(F e x-F e y)+e*((lam*x+U x)-(lam*y+U y)):=by unfold mixStage;ring
  rw [Eq]
  calc
    |(1-e*lam)*(F e x-F e y)+e*((lam*x+U x)-(lam*y+U y))|≤
      |(1-e*lam)*(F e x-F e y)|+|e*((lam*x+U x)-(lam*y+U y))|:=abs_add_le _ _
    _≤|x-y|:=by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr l1),abs_of_nonneg ep]
      nlinarith only [mul_le_mul_of_nonneg_left (hF x y) (sub_nonneg.mpr l1),
        mul_le_mul_of_nonneg_left (scaled_excess_lip U lam l0 aU sU x y) ep]

theorem abstract_spread_stage_lip (a:ℝ)(p:ℝ→ℝ)(e:ℝ)(ep:0<e)(hp:StageLip p):
    StageLip (spreadStage a p e):=by
  intro x y
  unfold spreadStage
  simp only [if_neg (ne_of_gt ep)]
  have Eq:a+e*p ((x-a)/e)-(a+e*p ((y-a)/e))=e*(p ((x-a)/e)-p ((y-a)/e)):=by ring
  rw [Eq,abs_mul,abs_of_pos ep]
  have H:=mul_le_mul_of_nonneg_left (hp ((x-a)/e) ((y-a)/e)) ep.le
  have E:(x-a)/e-(y-a)/e=(x-y)/e:=by ring
  rw [E,abs_div,abs_of_pos ep] at H
  have E':e*(|x-y|/e)=|x-y|:=by field_simp
  rw [E'] at H
  exact H

theorem abstract_low_shift_lip (s da e:ℝ)(p p0:ℝ→ℝ)(ep:0<e)
    (pp:0<p e)(p1:p e≤1)(lp0:StageLip p0):
    StageLip (lowShiftStage s da p p0 e):=by
  have E:lowShiftStage s da p p0 e=fun t=>(1-p e)*spreadStage 0 p0 e t+p e*max ((jLo s+e*da)/p e) t:=by
    funext t
    unfold lowShiftStage
    rw [if_neg (ne_of_gt pp)]
    ring
  rw [E]
  exact stage_mix_lip (abstract_spread_stage_lip 0 p0 e ep lp0) (stage_max_lip _) pp.le p1

theorem abstract_middle_spread_lip (s dq e:ℝ)(pL pC:ℝ→ℝ)(ep:0<e)
    (q0:0≤jQ s+e*dq)(q1:jQ s+e*dq≤1)(lL:StageLip pL)(lC:StageLip pC):
    StageLip (spreadStageB s dq pL pC e):=
  stage_mix_lip (abstract_spread_stage_lip (jLo s) pL e ep lL) (abstract_spread_stage_lip (jHi s) pC e ep lC) q0 q1

#print axioms scaled_excess_lip
#print axioms abstract_mix_stage_lip
#print axioms abstract_spread_stage_lip
#print axioms abstract_low_shift_lip
#print axioms abstract_middle_spread_lip
end
end OrderValue
