import MathProofs.CorrelationGapBlockThreeLipschitz
import MathProofs.CorrelationGapBlockThreeCoercivity
namespace MathProofs.CorrelationGapBlockThreeLattice
open MathProofs.CorrelationGapBlockThreeSharp
noncomputable section
set_option maxHeartbeats 1500000

def sqNorm (x y z:ℝ):ℝ:=x^2+y^2+z^2
def absNorm (x y z:ℝ):ℝ:=|x|+|y|+|z|

theorem R_quadratic_remainder (s x y z:ℝ)(hs:|s|≤1):
    |R s x y z-s*(x+y+z)|≤(3/2)*sqNorm x y z:=by
  have C:|x*y+y*z+z*x|≤sqNorm x y z:=by
    unfold sqNorm
    apply abs_le.mpr
    constructor
    · nlinarith only [sq_nonneg (x+y+z),sq_nonneg x,sq_nonneg y,sq_nonneg z]
    · nlinarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
  have N:0≤sqNorm x y z:=by unfold sqNorm;positivity
  rw [show R s x y z-s*(x+y+z)=(-s)*((7/24)*sqNorm x y z+(29/24)*(x*y+y*z+z*x)) by
      unfold R sqNorm;ring,abs_mul,abs_neg]
  calc
    _≤1*|((7/24)*sqNorm x y z+(29/24)*(x*y+y*z+z*x))|:=mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    _≤_:=by
      rw [one_mul]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg N]
      simp only [abs_of_nonneg (show (0:ℝ)≤7/24 by norm_num),
        abs_of_nonneg (show (0:ℝ)≤29/24 by norm_num)]
      linarith

theorem R_origin_bound (s x y z:ℝ)(hs:|s|≤1)(hx:|x|≤1)(hy:|y|≤1)(hz:|z|≤1):
    R s x y z≤4*absNorm x y z:=by
  have H:=R_lipschitz s x y z 0 0 0 hs hx hy hz (by norm_num) (by norm_num) (by norm_num)
  have Z:= (R_contacts s).1
  rw [Z,sub_zero] at H
  exact (le_abs_self _).trans (by simpa [absNorm] using H)

theorem local_rare_bound (t s k x y z a b c:ℝ)
    (ht:0≤t)(hs:|s|≤1)(hk:k≤1)
    (hx:|x|≤1)(hy:|y|≤1)(hz:|z|≤1)(ha:|a|≤1)(hb:|b|≤1)(hc:|c|≤1)
    (r0:R s a b c=0)(coerce:(1/20)*sqNorm (x-a) (y-b) (z-c)≤P x y z)
    (away:1/100≤sqNorm x y z):
    t*R s x y z+t^2*k-P x y z≤10000000*t^2*sqNorm x y z:=by
  have H:=R_lipschitz s x y z a b c hs hx hy hz ha hb hc
  rw [r0,sub_zero] at H
  have Rb:=mul_le_mul_of_nonneg_left ((le_abs_self (R s x y z)).trans H) ht
  have kb:=mul_le_mul_of_nonneg_left hk (sq_nonneg t)
  have X:=sq_nonneg (|x-a|-40*t)
  have Y:=sq_nonneg (|y-b|-40*t)
  have Z:=sq_nonneg (|z-c|-40*t)
  unfold sqNorm at coerce away ⊢
  have A:241*t^2≤10000000*t^2*(x^2+y^2+z^2):=by
    have H:=mul_le_mul_of_nonneg_left away (sq_nonneg t)
    nlinarith only [H,sq_nonneg t]
  nlinarith only [coerce,Rb,kb,X,Y,Z,A,sq_abs (x-a),sq_abs (y-b),sq_abs (z-c)]

theorem local_origin_bound (t s k x y z:ℝ)(ht:0<t)(hs:|s|≤1)(hk:k≤1)
    (hx:|x|≤1)(hy:|y|≤1)(hz:|z|≤1)(hzn:|z|≤1/100)
    (grid:k*t^2+t*s*(x+y+z)≤Q x y z):
    t*R s x y z+t^2*k-P x y z≤10000000*t^3:=by
  let M:=max |x| (max |y| |z|)
  have MX:|x|≤M:=le_max_left _ _
  have MY:|y|≤M:=(le_max_left _ _).trans (le_max_right _ _)
  have MZ:|z|≤M:=(le_max_right _ _).trans (le_max_right _ _)
  have Mp:0≤M:=(abs_nonneg x).trans MX
  have Hq:0≤sqNorm x y z:=by unfold sqNorm;positivity
  have Co:=origin_coercive x y z ((abs_le.mp hzn).1) ((abs_le.mp hzn).2)
  by_cases H:200*t≤M
  · have Rb:=R_origin_bound s x y z hs hx hy hz
    have RB:R s x y z≤12*M:=by unfold absNorm at Rb;linarith
    have E:=mul_le_mul_of_nonneg_left RB ht.le
    have B:=mul_le_mul_of_nonneg_left hk (sq_nonneg t)
    have S:M^2≤sqNorm x y z:=by
      rcases le_total |x| (max |y| |z|) with h|h
      · rcases le_total |y| |z| with h2|h2
        · dsimp [M];rw [max_eq_right h,max_eq_right h2,sq_abs];unfold sqNorm;nlinarith only [sq_nonneg x,sq_nonneg y]
        · dsimp [M];rw [max_eq_right h,max_eq_left h2,sq_abs];unfold sqNorm;nlinarith only [sq_nonneg x,sq_nonneg z]
      · dsimp [M];rw [max_eq_left h,sq_abs];unfold sqNorm;nlinarith only [sq_nonneg y,sq_nonneg z]
    have K:=mul_nonneg (sub_nonneg.mpr H) (show 0≤(1/10)*M+8*t by positivity)
    have T:0≤t^3:=by positivity
    unfold sqNorm at S
    nlinarith only [Co,E,B,S,K,sq_nonneg t,T]
  · have H':M≤200*t:=le_of_lt (lt_of_not_ge H)
    have X:=MX.trans H'
    have Y:=MY.trans H'
    have Z:=MZ.trans H'
    have XX:x^2≤(200*t)^2:=by
      have K:=mul_nonneg (sub_nonneg.mpr X) (show 0≤200*t+|x| by positivity)
      rw [←sq_abs x]
      nlinarith only [K]
    have YY:y^2≤(200*t)^2:=by
      have K:=mul_nonneg (sub_nonneg.mpr Y) (show 0≤200*t+|y| by positivity)
      rw [←sq_abs y]
      nlinarith only [K]
    have ZZ:z^2≤(200*t)^2:=by
      have K:=mul_nonneg (sub_nonneg.mpr Z) (show 0≤200*t+|z| by positivity)
      rw [←sq_abs z]
      nlinarith only [K]
    have A:|x*y*z|≤(200*t)^3:=by
      rw [abs_mul,abs_mul,pow_succ,pow_two]
      gcongr
    have T:=le_abs_self (x*y*z)
    have D:R s x y z-s*(x+y+z)≤180000*t^2:=by
      have Rb:=R_quadratic_remainder s x y z hs
      unfold sqNorm at Rb
      have S:=le_abs_self (R s x y z-s*(x+y+z))
      nlinarith only [Rb,S,XX,YY,ZZ]
    have E:=mul_le_mul_of_nonneg_left D ht.le
    have C:P x y z=Q x y z-x*y*z:=by unfold P Q;ring
    have T3:0≤t^3:=by positivity
    nlinarith only [grid,A,T,D,E,C,T3]

#print axioms R_quadratic_remainder
#print axioms local_rare_bound
#print axioms local_origin_bound
end
end MathProofs.CorrelationGapBlockThreeLattice
