import MathProofs.DecisionDispatchPersuasionCubicEnvelope
namespace DecisionDispatch
noncomputable section
set_option maxHeartbeats 1200000
/-- Two posterior means ±1/4 with scaled masses 1 and 1/2 at fair bias.
A partly pooled negative posterior costs strictly less than revealing both
means and hiding the residual balance at -1/2. -/
theorem persuasion_mixed_interior_example :
    ∃ r a b d:ℝ,
      0<r ∧ r<1/4 ∧ 0<a ∧ 0<b ∧ a+b=1/2 ∧
      a*r+b*(1/2)=1/8 ∧ a*r^3+b*(1/2)^3=1/64 ∧
      0<d ∧ d<2 ∧ d*(1/2+2*r)=1 ∧
      (1/4:ℝ)^2+a*r^2+b*(1/2)^2=(5-Real.sqrt 3)/32 ∧
      (3/32:ℝ)<(5-Real.sqrt 3)/32 ∧
      (5-Real.sqrt 3)/32<7/64:=by
  let s:=Real.sqrt 3
  have S:s^2=3:=Real.sq_sqrt (by norm_num)
  have P:0≤s:=Real.sqrt_nonneg _
  have L:1<s:=by nlinarith
  have U:s<2:=by nlinarith
  let r:ℝ:=(s-1)/4
  have rp:0<r:=by unfold r;linarith
  have rq:r<1/4:=by unfold r;linarith
  have R:8*r^2+4*r=1:=by unfold r;nlinarith
  let a:ℝ:=1/(8*(1/2-r))
  let b:ℝ:=1/2-a
  let d:ℝ:=1/(1/2+2*r)
  have E:0<1/2-r:=by linarith
  have A:0<a:=by unfold a;positivity
  have K:a*(1/2-r)=1/8:=by unfold a;field_simp [ne_of_gt E,show (1:ℝ)-2*r≠0 by linarith] <;> ring
  have B:0<b:=by
    unfold b
    have Z:0<a*(1/4-r):=mul_pos A (by linarith)
    nlinarith
  have M:a*r+b*(1/2)=1/8:=by unfold b;nlinarith
  have D:0<d:=by unfold d;positivity
  have H:d*(1/2+2*r)=1:=by unfold d;field_simp
  have D2:d<2:=by
    have Z:0<d*r:=mul_pos D rp
    nlinarith
  have T:a*r^3+b*(1/2)^3=1/64:=by
    have E1:=congrArg (fun x:ℝ=>x*(r^2+r/2+1/4)) K
    have E2:=congrArg (fun x:ℝ=>x/8) R
    unfold b
    nlinarith
  have C:(1/4:ℝ)^2+a*r^2+b*(1/2)^2=(5-s)/32:=by
    have E1:=congrArg (fun x:ℝ=>x*(r+1/2)) K
    have E2:4*r=s-1:=by unfold r;ring
    unfold b;nlinarith
  have S2:3/2<s:=by nlinarith
  have L1:(3/32:ℝ)<(5-s)/32:=by linarith
  have L2:(5-s)/32<7/64:=by linarith
  have AB:a+b=1/2:=by unfold b;ring
  exact ⟨r,a,b,d,rp,rq,A,B,AB,M,T,D,D2,H,C,L1,L2⟩
#print axioms persuasion_mixed_interior_example
end
end DecisionDispatch
