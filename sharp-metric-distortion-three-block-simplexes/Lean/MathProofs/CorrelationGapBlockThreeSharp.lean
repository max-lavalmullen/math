import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace MathProofs.CorrelationGapBlockThreeSharp
noncomputable section
def P (x y z : ℝ) : ℝ :=
  (49/324)*(x^2+y^2+z^2)+(23/324)*(x*y+y*z+z*x)-x*y*z

theorem diagonal_nonneg (t z:ℝ) (ht0:-(1/3:ℝ)≤t)(ht1:t≤2/3)(hz:z≤2/3) :
    0≤P t t z := by
  by_cases h:t≤50/81
  · have H:0≤(3*t+1)*(50-81*t):=mul_nonneg (by linarith) (by linarith)
    have W:=mul_nonneg (sq_nonneg t) H
    have Q:=sq_nonneg ((49/162)*z+(23/162)*t-t^2)
    unfold P
    nlinarith only [W,Q]
  · have h':(50/81:ℝ)≤t:=le_of_lt (lt_of_not_ge h)
    have H:=mul_nonneg (show 0≤t-50/81 by linarith) (show 0≤t+50/81-23/162 by linarith)
    have J:0≤t^2-(23/162)*t-(49/324)*(z+2/3):=by nlinarith only [H,hz]
    have K:=mul_nonneg (sub_nonneg.mpr hz) J
    have L:=mul_nonneg (show 0≤2-3*t by linarith) (show 0≤285*t+98 by linarith)
    unfold P
    nlinarith only [K,L]

theorem pair_average_nonneg (x y z:ℝ)
    (hx0:-(1/3:ℝ)≤x)(hx1:x≤2/3)(hy0:-(1/3:ℝ)≤y)(hy1:y≤2/3)
    (hz0:-(25/108:ℝ)≤z)(hz1:z≤2/3) : 0≤P x y z := by
  have H:=diagonal_nonneg ((x+y)/2) z (by linarith) (by linarith) hz1
  have Q:=mul_nonneg (show 0≤z+25/108 by linarith) (sq_nonneg (x-y))
  unfold P at H ⊢
  nlinarith only [H,Q]

theorem cubic_majorant (x y z:ℝ)
    (hx0:-(1/3:ℝ)≤x)(hx1:x≤2/3)(hy0:-(1/3:ℝ)≤y)(hy1:y≤2/3)
    (hz0:-(1/3:ℝ)≤z)(hz1:z≤2/3) : 0≤P x y z := by
  by_cases hz:-(25/108:ℝ)≤z
  · exact pair_average_nonneg x y z hx0 hx1 hy0 hy1 hz hz1
  by_cases hy:-(25/108:ℝ)≤y
  · have H:=pair_average_nonneg x z y hx0 hx1 hz0 hz1 hy hy1
    unfold P at H ⊢
    nlinarith only [H]
  by_cases hx:-(25/108:ℝ)≤x
  · have H:=pair_average_nonneg y z x hy0 hy1 hz0 hz1 hx hx1
    unfold P at H ⊢
    nlinarith only [H]
  · have X:x≤0:=by linarith
    have Y:y≤0:=by linarith
    have Z:z≤0:=by linarith
    have XY:=mul_nonneg_of_nonpos_of_nonpos X Y
    have YZ:=mul_nonneg_of_nonpos_of_nonpos Y Z
    have ZX:=mul_nonneg_of_nonpos_of_nonpos Z X
    have XYZ:=mul_nonpos_of_nonneg_of_nonpos XY Z
    unfold P
    nlinarith only [XY,YZ,ZX,XYZ,sq_nonneg x,sq_nonneg y,sq_nonneg z]

#print axioms cubic_majorant
end
end MathProofs.CorrelationGapBlockThreeSharp
