import MathProofs.OrderValueActiveSecondOrder.CrossingRigidity
import MathProofs.OrderValueActiveSecondOrder.LowerLimit
namespace OrderValue
namespace HeterogeneousSure
noncomputable section
set_option maxHeartbeats 1500000

def refinedWitnessDeficit (u v j j2 A e er H:ℝ):ℝ:=
  let D:ℝ:=(1+u^2)*(1+2*u^2)
  (3*u+2*u^3+D/(5*v)+er+(1-e)*(v-u)/2+
      (1-e)*((1+u^2)*j+D*j*j2*H/(2*v))+A/v)/(D*(5/2+u/(2*v)))

theorem refined_witness_deficit_identity (r t A e H:ℝ)(rp:0<r)(tp:0<t)(Ap:0≤A):
    let m:=r^2
    let N:ℝ:=(m+1)*(m+2)
    let S:ℝ:=(1-e)*(m-(t-1)/2-(m+1)/(A+1)-N*H/(2*t*(A+1)*(A+2)))-A/t
    r*(2/5 - m*S/(N*(5/2+1/(2*t)))) =
      refinedWitnessDeficit (1/r) (t/r) (r/(A+1)) (r/(A+2)) (A/r^2) e (e*r) H:=by
  dsimp [refinedWitnessDeficit]
  field_simp [rp.ne',tp.ne',show A+1≠0 by linarith,show A+2≠0 by linarith] <;> ring

/-- After multiplying by the mesoscopic scale, retain the two leading
penalties and explicitly bound every smaller nonnegative term. -/
theorem refined_witness_coefficient (s u v j j2 A e er H b:ℝ)
    (sp:0<s)(un:0≤u)(vp:0<v)(uv:u≤v)(j0:0≤j)(j20:0≤j2)(An:0≤A)
    (en:0≤e)(e1:e≤1)(er0:0≤er)(Hn:0≤H)
    (bp:0<b)(b2:b^2=2/5)(vb:v≤b)(bu:b-v≤u):
    let D:ℝ:=(1+u^2)*(1+2*u^2)
    s*(refinedWitnessDeficit u v (j/s) (j2/s) (A/s) e er H-2*b/5)≤
      (2/5)*(s*(3*u+2*u^3)+(s*(3*u^2+2*u^4))/(5*v)+s*u^2/(2*v)+s*er+
        (1+u^2)*j+D*j*j2*(H/s)/(2*v)+A/v):=by
  dsimp only
  let D:ℝ:=(1+u^2)*(1+2*u^2)
  let N:ℝ:=3*u+2*u^3+D/(5*v)+er+(1-e)*(v-u)/2+(1-e)*((1+u^2)*(j/s)+D*(j/s)*(j2/s)*H/(2*v))+(A/s)/v
  let C:ℝ:=D*(5/2+u/(2*v))
  have D1:1≤D:=by dsimp [D];nlinarith only [sq_nonneg u,sq_nonneg (u^2)]
  have Cmin:5/2≤C:=by
    dsimp [C];nlinarith only [mul_nonneg (sub_nonneg.mpr D1) (show (0:ℝ)≤5/2+u/(2*v) by positivity),show 0≤u/(2*v) by positivity]
  have q0:0≤1-e:=sub_nonneg.mpr e1
  have vu:0≤v-u:=sub_nonneg.mpr uv
  have N0:0≤N:=by dsimp [N];positivity
  have K:N/C≤(2/5)*N:=by
    calc
      _≤N/(5/2):=div_le_div_of_nonneg_left N0 (by norm_num) Cmin
      _=_:=by ring
  have L:=mul_le_mul_of_nonneg_left (sub_le_sub_right K (2*b/5)) sp.le
  have lead:1/(5*v)+v/2-b≤u^2/(2*v):=by
    rw [crossing_square_identity v b vp b2]
    have I:(v-b)^2≤u^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr bu) (show 0≤u+(b-v) by linarith)]
    linarith only [div_le_div_of_nonneg_right I (by positivity:0≤2*v)]
  have DD:D/(5*v)-1/(5*v)=(3*u^2+2*u^4)/(5*v):=by dsimp [D];ring
  have Mid:(1-e)*(v-u)/2≤v/2:=by
    nlinarith only [mul_nonneg en vp.le,mul_nonneg (sub_nonneg.mpr e1) un]
  have P:0≤(1+u^2)*(j/s)+D*(j/s)*(j2/s)*H/(2*v):=by positivity
  have J:(1-e)*((1+u^2)*(j/s)+D*(j/s)*(j2/s)*H/(2*v))≤
      (1+u^2)*(j/s)+D*(j/s)*(j2/s)*H/(2*v):=by nlinarith only [mul_nonneg en P]
  have Sum:N-b≤3*u+2*u^3+(3*u^2+2*u^4)/(5*v)+u^2/(2*v)+er+
      (1+u^2)*(j/s)+D*(j/s)*(j2/s)*H/(2*v)+(A/s)/v:=by dsimp [N];linarith only [lead,DD,Mid,J]
  have SS:=mul_le_mul_of_nonneg_left Sum sp.le
  have EE:s*(3*u+2*u^3+(3*u^2+2*u^4)/(5*v)+u^2/(2*v)+er+
      (1+u^2)*(j/s)+D*(j/s)*(j2/s)*H/(2*v)+(A/s)/v)=
      s*(3*u+2*u^3)+(s*(3*u^2+2*u^4))/(5*v)+s*u^2/(2*v)+s*er+
      (1+u^2)*j+D*j*j2*(H/s)/(2*v)+A/v:=by field_simp;ring
  rw [EE] at SS
  change s*(N/C-2*b/5)≤_
  linarith only [L,SS]

#print axioms refined_witness_deficit_identity
#print axioms refined_witness_coefficient
end
end HeterogeneousSure
end OrderValue
