import MathProofs.CorrelationGapDiffuseSureUniformExpansion
namespace MathProofs.DiffuseTwoSure
noncomputable section
set_option maxHeartbeats 0

theorem unit_square (a:ℝ)(a0:0≤a)(a1:a≤1):0≤a^2 ∧ a^2≤1:=by
  constructor
  · positivity
  · nlinarith only [mul_nonneg a0 (sub_nonneg.mpr a1),a1]

theorem unit_cube (a:ℝ)(a0:0≤a)(a1:a≤1):0≤a^3 ∧ a^3≤1:=by
  constructor
  · positivity
  · have S:=unit_square a a0 a1
    nlinarith only [mul_le_mul_of_nonneg_right S.2 a0,a1]

theorem unit_mix (a b:ℝ)(a0:0≤a)(a1:a≤1)(b0:0≤b)(b1:b≤1):
    0≤a*b ∧ a*b≤1:=⟨mul_nonneg a0 b0,by nlinarith only [mul_le_mul_of_nonneg_right a1 b0,b1]⟩

theorem finite_coefficient_bounds (x d a b c:ℝ)
    (X:0≤x)(X1:x≤1)(D:0≤d)(D1h:d≤1)
    (A:0≤a)(A1:a≤1)(B:0≤b)(B1:b≤1)(C:0≤c)(C1:c≤1):
    |D3 x d|≤2 ∧ |D2 x d|≤2 ∧ 1/2≤R3 x d ∧
    0≤R2 x d ∧ R2 x d≤8 ∧ |D1 x d a b c|≤5 ∧
    |D0 a b c|≤3 ∧ 0≤R1 x d a ∧ R1 x d a≤6 ∧ 0≤R0 a ∧ R0 a≤1:=by
  have XS:=unit_square x X X1
  have XC:=unit_cube x X X1
  have DS:=unit_square d D D1h
  have DC:=unit_cube d D D1h
  have AS:=unit_square a A A1
  have AC:=unit_cube a A A1
  have BS:=unit_square b B B1
  have BC:=unit_cube b B B1
  have CS:=unit_square c C C1
  have CC:=unit_cube c C C1
  have M1:=unit_mix (a^2) d AS.1 AS.2 D D1h
  have M2:=unit_mix a d A A1 D D1h
  have M3:=unit_mix (b^2) d BS.1 BS.2 D D1h
  have M4:=unit_mix b d B B1 D D1h
  have M5:=unit_mix (c^2) x CS.1 CS.2 X X1
  have M6:=unit_mix c x C C1 X X1
  have U0:0≤a*(1-a)*(1-d):=mul_nonneg (mul_nonneg A (by linarith)) (by linarith)
  have U1:a*(1-a)*(1-d)≤1:=by
    have H:=unit_mix a (1-a) A A1 (by linarith) (by linarith)
    exact (unit_mix (a*(1-a)) (1-d) H.1 H.2 (by linarith) (by linarith)).2
  have W0:0≤a*(1-a)*(a+1):=mul_nonneg (mul_nonneg A (by linarith)) (by positivity)
  have W1:a*(1-a)*(a+1)≤2:=by
    have H:=unit_mix a (1-a) A A1 (by linarith) (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right H.2 (show 0≤a+1 by positivity),A1]
  constructor
  · rw [abs_le];unfold D3;constructor <;> linarith only [DS.1,DS.2,DC.1,DC.2,XC.1,XC.2]
  constructor
  · rw [abs_le];unfold D2;constructor <;> linarith only [D,D1h,DS.1,DS.2,XS.1,XS.2]
  constructor
  · unfold R3;linarith only [X1,D,DS.1,DC.2]
  constructor
  · unfold R2;linarith only [DS.1,D,X1]
  constructor
  · unfold R2;linarith only [DS.2,D1h,X]
  constructor
  · rw [abs_le];unfold D1;constructor <;> linarith only [M1.1,M1.2,AS.1,AS.2,M2.1,M2.2,A,A1,M3.1,M3.2,M4.1,M4.2,M5.1,M5.2,M6.1,M6.2,D,D1h,X,X1]
  constructor
  · rw [abs_le];unfold D0;constructor <;> linarith only [AC.1,AC.2,A,A1,BC.1,BC.2,BS.1,BS.2,B,B1,CC.1,CC.2,C,C1]
  constructor
  · unfold R1
    nlinarith only [U0,D,X1]
  constructor
  · unfold R1
    nlinarith only [U1,D1h,X]
  constructor
  · unfold R0
    nlinarith only [W0]
  · unfold R0
    nlinarith only [W1]

#print axioms finite_coefficient_bounds
end
end MathProofs.DiffuseTwoSure
