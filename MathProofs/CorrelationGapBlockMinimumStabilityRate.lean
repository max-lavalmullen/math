import MathProofs.CorrelationGapBlockMinimumStabilityCoordR0
import MathProofs.CorrelationGapBlockMinimumStabilityCoordR1
import MathProofs.CorrelationGapBlockMinimumStabilityCoordR2
namespace MathProofs.CorrelationGapBlockMinimumGrid
noncomputable section
set_option maxHeartbeats 0

/-- Exact deviation from the quadratic asymptote, residue zero. -/
theorem r0_rate (m:ℝ)(hm:3≤ m):
    27-R0Coord.K m/(3*m)^2=(90*m-66)/(4*m^2+3*m-3):=by
  have E:0 < m:=by linarith
  have D:0 < 4*m^2+3*m-3:=by nlinarith [sq_nonneg (m-3)]
  have H:=R0Coord.hd_pos m (by linarith:2≤ m)
  unfold R0Coord.K R0Coord.hcoef R0Coord.hn R0Coord.hd at *
  field_simp [E.ne',D.ne',H.ne'] <;> ring

theorem r0_rate_bound (m:ℝ)(hm:3≤ m):
    0 < 27-R0Coord.K m/(3*m)^2 ∧ 27-R0Coord.K m/(3*m)^2≤(45/2)/m:=by
  rw [r0_rate m hm]
  have E:0 < m:=by linarith
  have D:0 < 4*m^2+3*m-3:=by nlinarith [sq_nonneg (m-3)]
  constructor
  · exact div_pos (by linarith) D
  · apply (div_le_div_iff₀ D E).2
    nlinarith

/-- Exact deviation from the quadratic asymptote, residue one. -/
theorem r1_rate (m:ℝ)(hm:2≤ m):
    R1Coord.K m/(3*m+1)^2-27=(180*m^2+93*m-3)/(m*(4*m^2-3*m-3)):=by
  have E:0 < m:=by linarith
  have B:0 < 3*m+1:=by linarith
  have D:0 < 4*m^2-3*m-3:=by nlinarith [sq_nonneg (m-2)]
  have H:=R1Coord.hd_pos m hm
  unfold R1Coord.K R1Coord.hcoef R1Coord.hn R1Coord.hd at *
  field_simp [E.ne',B.ne',D.ne',H.ne'] <;> ring

theorem r1_rate_bound (m:ℝ)(hm:2≤ m):
    0 < R1Coord.K m/(3*m+1)^2-27 ∧ R1Coord.K m/(3*m+1)^2-27≤150/m:=by
  rw [r1_rate m hm]
  have E:0 < m:=by linarith
  have D:0 < 4*m^2-3*m-3:=by nlinarith [sq_nonneg (m-2)]
  constructor
  · apply div_pos _ (mul_pos E D)
    nlinarith [sq_nonneg (m-2)]
  · apply (div_le_div_iff₀ (mul_pos E D) E).2
    have H:180*m^2+93*m-3≤150*(4*m^2-3*m-3):=by nlinarith [sq_nonneg (m-2)]
    nlinarith [mul_le_mul_of_nonneg_right H E.le]

theorem r2_rate (m:ℝ)(hm:9≤ m):
    R2Coord.K m/(3*m+2)^3=4:=by
  have E:0 < 3*m+2:=by linarith
  unfold R2Coord.K R2Coord.hcoef R2Coord.hn R2Coord.hd
  field_simp [E.ne'] <;> ring

#print axioms r0_rate
#print axioms r0_rate_bound
#print axioms r1_rate
#print axioms r1_rate_bound
#print axioms r2_rate
end
end MathProofs.CorrelationGapBlockMinimumGrid
