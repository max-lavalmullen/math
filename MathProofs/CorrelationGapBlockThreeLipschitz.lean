import MathProofs.CorrelationGapBlockThreeLattice
namespace MathProofs.CorrelationGapBlockThreeLattice
noncomputable section
set_option maxHeartbeats 1500000

theorem abs_square_diff (x a:ℝ)(hx:|x|≤1)(ha:|a|≤1):
    |x^2-a^2|≤2*|x-a|:=by
  rw [show x^2-a^2=(x-a)*(x+a) by ring,abs_mul]
  have H:|x+a|≤2:=(abs_add_le x a).trans (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left H (abs_nonneg (x-a))]

theorem abs_cross_diff (x y a b:ℝ)(hx:|x|≤1)(hb:|b|≤1):
    |x*y-a*b|≤|x-a|+|y-b|:=by
  rw [show x*y-a*b=x*(y-b)+b*(x-a) by ring]
  calc
    _≤|x*(y-b)|+|b*(x-a)|:=abs_add_le _ _
    _=|x| * |y-b| + |b| * |x-a|:=by rw [abs_mul,abs_mul]
    _≤_:=by
      have X:=mul_le_mul_of_nonneg_right hx (abs_nonneg (y-b))
      have B:=mul_le_mul_of_nonneg_right hb (abs_nonneg (x-a))
      linarith

theorem abs_three_sum (a b c:ℝ):
    |a+b+c|≤|a|+|b|+|c|:=by
  exact (abs_add_le (a+b) c).trans (add_le_add_right (abs_add_le a b) _)

theorem R_lipschitz (s x y z a b c:ℝ)(hs:|s|≤1)
    (hx:|x|≤1)(hy:|y|≤1)(hz:|z|≤1)(ha:|a|≤1)(hb:|b|≤1)(hc:|c|≤1):
    |R s x y z-R s a b c|≤4*(|x-a|+|y-b|+|z-c|):=by
  let D:=|x-a|+|y-b|+|z-c|
  let L:ℝ:=(x-a)+(y-b)+(z-c)
  let Q:ℝ:=(x^2-a^2)+(y^2-b^2)+(z^2-c^2)
  let X:ℝ:=(x*y-a*b)+(y*z-b*c)+(z*x-c*a)
  have Lb:|L|≤D:=abs_three_sum _ _ _
  have Qb:|Q|≤2*D:=by
    have H:=abs_three_sum (x^2-a^2) (y^2-b^2) (z^2-c^2)
    have A:=abs_square_diff x a hx ha
    have B:=abs_square_diff y b hy hb
    have C:=abs_square_diff z c hz hc
    dsimp [Q,D]
    linarith
  have Xb:|X|≤2*D:=by
    have H:=abs_three_sum (x*y-a*b) (y*z-b*c) (z*x-c*a)
    have A:=abs_cross_diff x y a b hx hb
    have B:=abs_cross_diff y z b c hy hc
    have C:=abs_cross_diff z x c a hz ha
    dsimp [X,D]
    linarith
  have E:R s x y z-R s a b c=s*(L-(7/24)*Q-(29/24)*X):=by
    unfold R L Q X
    ring
  rw [E,abs_mul]
  have K:|L-(7/24)*Q-(29/24)*X|≤4*D:=by
    have H:=abs_three_sum L (-(7/24)*Q) (-(29/24)*X)
    rw [show L-(7/24)*Q-(29/24)*X=L+(-(7/24)*Q)+(-(29/24)*X) by ring]
    apply H.trans
    rw [abs_mul,abs_mul]
    simp only [abs_neg,abs_of_nonneg (show (0:ℝ)≤7/24 by norm_num),
      abs_of_nonneg (show (0:ℝ)≤29/24 by norm_num)]
    linarith only [Lb,Qb,Xb]
  calc
    _≤1*|L-(7/24)*Q-(29/24)*X|:=mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    _≤_:=by simpa [D] using K

#print axioms R_lipschitz
end
end MathProofs.CorrelationGapBlockThreeLattice
