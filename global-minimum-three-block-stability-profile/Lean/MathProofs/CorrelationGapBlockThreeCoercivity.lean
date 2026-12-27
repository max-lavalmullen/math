import MathProofs.CorrelationGapBlockThreeSharp
namespace MathProofs.CorrelationGapBlockThreeSharp
noncomputable section
set_option maxHeartbeats 1500000

theorem origin_coercive (x y z:ℝ)(hz0:-(1/100:ℝ)≤z)(hz1:z≤1/100):
    (1/10)*(x^2+y^2+z^2)≤P x y z:=by
  have B: x*y*z≤(1/100)*((x^2+y^2)/2):=by
    by_cases H:0≤x*y
    · have E:=mul_nonneg H (show 0≤1/100-z by linarith)
      nlinarith only [E,sq_nonneg (x-y)]
    · have E:=mul_nonneg (show 0≤-(x*y) by linarith) (show 0≤z+1/100 by linarith)
      nlinarith only [E,sq_nonneg (x+y)]
  unfold P
  nlinarith only [B,sq_nonneg (x+y+z),sq_nonneg x,sq_nonneg y,sq_nonneg z]

theorem active_coercive (u v w:ℝ)
    (hu0:-(1/100:ℝ)≤u)(hu1:u≤1/100)(hv0:0≤v)(hv1:v≤1/100)(hw0:0≤w)(hw1:w≤1/100):
    (1/20)*(u^2+v^2+w^2)≤P (11/21+u) (-(1/3)+v) (-(1/3)+w):=by
  have UV:=mul_nonneg (show 0≤u+1/100 by linarith) hv0
  have UW:=mul_nonneg (show 0≤u+1/100 by linarith) hw0
  have VW:=mul_nonneg hv0 (show 0≤1/100-w by linarith)
  have UVW:=mul_nonneg (show 0≤1/100-u by linarith) (mul_nonneg hv0 hw0)
  have V2:=mul_nonneg hv0 (show 0≤1-v by linarith)
  have W2:=mul_nonneg hw0 (show 0≤1-w by linarith)
  unfold P
  nlinarith only [UV,UW,VW,UVW,V2,W2,sq_nonneg u,sq_nonneg v,sq_nonneg w,hv0,hw0]

theorem full_coercive (u v w:ℝ)
    (hu0:0≤u)(hu1:u≤1/100)(hv0:0≤v)(hv1:v≤1/100)(hw0:0≤w)(hw1:w≤1/100):
    (1/20)*(u^2+v^2+w^2)≤P (2/3-u) (2/3-v) (2/3-w):=by
  have UV:=mul_nonneg hu0 (show 0≤1/100-v by linarith)
  have VW:=mul_nonneg hv0 (show 0≤1/100-w by linarith)
  have WU:=mul_nonneg hw0 (show 0≤1/100-u by linarith)
  have UVW:=mul_nonneg (mul_nonneg hu0 hv0) hw0
  have U2:=mul_nonneg hu0 (show 0≤1-u by linarith)
  have V2:=mul_nonneg hv0 (show 0≤1-v by linarith)
  have W2:=mul_nonneg hw0 (show 0≤1-w by linarith)
  unfold P
  nlinarith only [UV,VW,WU,UVW,U2,V2,W2,sq_nonneg u,sq_nonneg v,sq_nonneg w,hu0,hv0,hw0]

#print axioms origin_coercive
#print axioms active_coercive
#print axioms full_coercive
end
end MathProofs.CorrelationGapBlockThreeSharp
