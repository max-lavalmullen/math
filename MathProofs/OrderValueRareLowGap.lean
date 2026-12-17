import MathProofs.OrderValueRareBalanceSlack

namespace OrderValue

/-- Below the sure-offer threshold, the shoulder gap alone is uniformly too small
to approach the sharp affine constant. Here q is the shoulder tail mass and d its Jensen gap. -/
theorem rare_low_affine_scalar_gap {a b q d H R : ℝ}
    (a0 : 0≤a) (low : a+b≤1)
    (td : d≤q*a/2) (qb : q+d≤b)
    (hr : 1≤H) (dr : d=6*(R-H)) :
    (48/49:ℝ)*R≤H := by
  have s := mul_le_mul_of_nonneg_right qb a0
  have rat : d*(2+a)≤a*b := by nlinarith only [td,s]
  have L := mul_le_mul_of_nonneg_left (show b≤1-a by linarith only [low]) a0
  have X : d*(2+a)≤1/4 := by
    nlinarith only [rat,L,sq_nonneg (a-1/2)]
  have B : d≤1/8 := by
    by_contra h
    have P := mul_pos (sub_pos.mpr (lt_of_not_ge h)) (show 0<2+a by linarith only [a0])
    nlinarith only [X,P,a0]
  linarith only [B,hr,dr]

#print axioms rare_low_affine_scalar_gap
end OrderValue
