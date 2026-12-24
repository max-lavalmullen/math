import MathProofs.OrderValueActiveSecondOrder.LowerLimit
import MathProofs.OrderValueActiveSecondOrder.CrossingRigidity
namespace OrderValue
namespace HeterogeneousSure
noncomputable section
set_option maxHeartbeats 1500000

/-- The conservative two-level construction has error O(m^(-3/4))
relative to the two-term sharp loss, with explicit uniform constant. -/
theorem normalized_witness_rate (u v w A e er b q:ℝ)
    (un:0≤u)(u1:u≤1)(uq:u≤q)(qn:0≤q)(vmin:1/4≤v)(vb:v≤b)(bu:b-v≤u)
    (bp:0<b)(b2:b^2=2/5)(wn:0≤w)(wq:w≤q)(An:0≤A)(Aq:A≤q)
    (en:0≤e)(e1:e≤1)(erq:er≤q):
    normalized_witness_deficit u v w A e er≤2*b/5+10*q:=by
  let D:ℝ:=(1+u^2)*(1+2*u^2)
  have vp:0<v:=by linarith
  have u2:u^2≤q:=by nlinarith only [mul_nonneg un (sub_nonneg.mpr u1),uq]
  have u3:u^3≤q:=by nlinarith only [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr u1),u2]
  have u4:u^4≤u^2:=by
    have H:u^2≤1:=by nlinarith only [mul_nonneg un (sub_nonneg.mpr u1),u1]
    nlinarith only [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr H)]
  have D1:1≤D:=by dsimp [D];nlinarith only [sq_nonneg u,sq_nonneg (u^2)]
  have Ddiff:D-1≤5*u^2:=by dsimp [D];nlinarith only [u4]
  have lead:1/(5*v)+v/2≤b+2*q:=by
    rw [crossing_square_identity v b vp b2]
    have I:(v-b)^2≤u^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr bu) (show 0≤u+(b-v) by linarith)]
    have T:(v-b)^2/(2*v)≤2*q:=by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [I,u2,mul_nonneg qn (show 0≤4*v-1 by linarith)]
    linarith only [T]
  have DD:D/(5*v)-1/(5*v)≤4*q:=by
    rw [←sub_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [Ddiff,u2,mul_nonneg qn (show 0≤20*v-5 by linarith)]
  have U:3*u+2*u^3≤5*q:=by linarith only [uq,u3]
  have Mid:(1-e)*(v-u)/2≤v/2:=by
    nlinarith only [mul_nonneg en vp.le,mul_nonneg (sub_nonneg.mpr e1) un]
  have L:(1-e)*(2*(1+u^2)+1-A)*w≤5*q:=by
    have U2:u^2≤1:=by nlinarith only [mul_nonneg un (sub_nonneg.mpr u1),u1]
    have T:2*(1+u^2)+1-A≤5:=by linarith only [U2,An]
    have I:=mul_le_mul_of_nonneg_left T (sub_nonneg.mpr e1)
    have J:(1-e)*5≤5:=by linarith
    have W:=mul_le_mul_of_nonneg_right (I.trans J) wn
    linarith only [W,wq]
  have last:A/v≤4*q:=by
    apply (div_le_iff₀ vp).mpr
    nlinarith only [Aq,mul_nonneg qn (show 0≤4*v-1 by linarith)]
  have num:3*u+2*u^3+D/(5*v)+er+(1-e)*(v-u)/2+(1-e)*(2*(1+u^2)+1-A)*w+A/v≤b+21*q:=by
    linarith only [lead,DD,U,erq,Mid,L,last]
  have den:5/2≤D*(5/2+u/(2*v)):=by
    have I:0≤u/(2*v):=by positivity
    nlinarith only [mul_nonneg (sub_nonneg.mpr D1) (show 0≤5/2+u/(2*v) by positivity),I]
  unfold normalized_witness_deficit
  change (3*u+2*u^3+D/(5*v)+er+(1-e)*(v-u)/2+(1-e)*(2*(1+u^2)+1-A)*w+A/v)/(D*(5/2+u/(2*v)))≤2*b/5+10*q
  apply (div_le_iff₀ (by linarith only [den])).mpr
  have H:=mul_le_mul_of_nonneg_left den (show 0≤2*b/5+10*q by positivity)
  nlinarith only [num,H,qn]

#print axioms normalized_witness_rate
end
end HeterogeneousSure
end OrderValue
