import MathProofs.OrderValueActiveSecondOrder.ThirdOrderProfileComponents
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderSharpIntensityFamily
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- All four scaled costs are simultaneously bounded by the third-order
normalized correction. -/
theorem scaled_four_budget (m:ℕ)(z w b δ K lam:ℝ)
    (Q:ExactThirdOrderData m z b δ K lam)(wp:0<w)(zp:0<z)(w2:w^2=z):
    Q.A/w+lam*(w^3*Q.q)+lam*(Q.D/w^5)+w*((Q.t:ℝ)/z-b)^2/(2*((Q.t:ℝ)/z)) ≤ 
      w*(δ*((5/2)*(((m:ℝ)+1)*((m:ℝ)+2))/(m:ℝ)^2+90*K/z)-b):=by
  have H:=mul_le_mul_of_nonneg_left Q.bound wp.le
  have E1:w*(Q.A/z)=Q.A/w:=by
    have I:Q.A/z=Q.A/w^2:=congrArg (fun r:ℝ=>Q.A/r) w2.symm
    rw [I];field_simp [wp.ne'] <;> ring
  have E2:w*(lam*z*Q.q)=lam*(w^3*Q.q):=by
    calc
      _=w*(lam*w^2*Q.q):=congrArg (fun r:ℝ=>w*(lam*r*Q.q)) w2.symm
      _=_:=by ring
  have E3:w*(lam*(Q.D/z^3))=lam*(Q.D/w^5):=by
    have I:Q.D/z^3=Q.D/(w^2)^3:=congrArg (fun r:ℝ=>Q.D/r^3) w2.symm
    rw [I];field_simp [wp.ne'] <;> ring
  rw [mul_add,mul_add,mul_add,E1,E2,E3] at H
  convert H using 1
  ring

theorem component_at_infty (b γ a d:ℝ)(bp:0<b)(γp:0<γ)
    (H:∀ L:ℝ,0<L → mesoscopicIntegral b γ L/2 ≤ a ∧ mesoscopicIntegral b γ L/(2*b^2) ≤ d):
    1/(2*b*γ) ≤ a ∧ 1/(2*b^3*γ) ≤ d:=by
  have Ex:Tendsto (fun L:ℝ=>Real.exp (-b*γ*L)) atTop (𝓝 0):=by
    have B:Tendsto (fun L:ℝ=>(b*γ)*L) atTop atTop:=(tendsto_const_mul_atTop_of_pos (mul_pos bp γp)).2 tendsto_id
    have N:=tendsto_neg_atTop_atBot.comp B
    exact (Real.tendsto_exp_atBot.comp N).congr (fun _=>by simp [Function.comp_def] <;> ring)
  have I:Tendsto (fun L:ℝ=>mesoscopicIntegral b γ L) atTop (𝓝 (1/(b*γ))) :=by
    unfold mesoscopicIntegral
    simp only [γp.ne',if_false]
    convert ((tendsto_const_nhds (x:=(1:ℝ))).sub Ex).div_const (b*γ) using 1 <;> norm_num
  have A:=le_of_tendsto (I.div_const 2) (by filter_upwards [eventually_gt_atTop (0:ℝ)] with L lp;exact (H L lp).1)
  have D:=le_of_tendsto (I.div_const (2*b^2)) (by filter_upwards [eventually_gt_atTop (0:ℝ)] with L lp;exact (H L lp).2)
  constructor
  · convert A using 1;field_simp <;> ring <;> simp
  · convert D using 1;field_simp <;> ring <;> simp

/-- Equality in the sharp third-order budget determines all four
individual costs, not just the total. -/
theorem four_costs_rigid (b a d q r:ℝ)(bp:0<b)(b2:b^2=2/5)
    (A:1/(2*Real.sqrt b) ≤ a)(D:1/(2*b^2*Real.sqrt b) ≤ d)
    (Q:5/(2*Real.sqrt b) ≤ q)(rn:0 ≤ r)
    (budget:a+(2/5)*q+(2/5)*d+r ≤ 2/Real.sqrt b):
    a=1/(2*Real.sqrt b) ∧ d=1/(2*b^2*Real.sqrt b) ∧ q=5/(2*Real.sqrt b) ∧ r=0:=by
  have E:1/(2*Real.sqrt b)+(2/5)*(5/(2*Real.sqrt b))+(2/5)*(1/(2*b^2*Real.sqrt b))=2/Real.sqrt b:=by
    rw [b2]
    ring
  rw [←E] at budget
  exact ⟨le_antisymm (by linarith only [A,D,Q,rn,budget]) A,
    le_antisymm (by linarith only [A,D,Q,rn,budget]) D,
    le_antisymm (by linarith only [A,D,Q,rn,budget]) Q,
    le_antisymm (by linarith only [A,D,Q,rn,budget]) rn⟩

#print axioms scaled_four_budget
#print axioms component_at_infty
#print axioms four_costs_rigid
end
end HeterogeneousSure
end OrderValue
