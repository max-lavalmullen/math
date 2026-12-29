import Mathlib
namespace MathProofs.DiffuseTwoSure
noncomputable section
set_option maxHeartbeats 0

def Dnum (x d:ℝ):ℝ:=3*d^2-5*d^3-x^3
def Rnum (x d:ℝ):ℝ:=10-6*x+3*d+3*d^2-d^3
def Dcurved (u v t:ℝ):ℝ:=(1-(v-u))^3/6-((1-t^3)/3-v*(1-t^2)/2+u^2*(1-t)/2)
def Rcurved (u v:ℝ):ℝ:=1/2+v+(1-(v-u))^3/6
def lambdaLower:ℝ:=1467/100000

/-- An exact cubic factorization avoids any derivative or uniqueness
assumptions for the separated objective. -/
theorem separated_gap (l X B x d:ℝ)
    (hx:X^2=2*l)(hd:(5-l)*B^2-2*(1-l)*B+l=0):
    (Dnum X B-l*Rnum X B)-(Dnum x d-l*Rnum x d)=
      (x-X)^2*(x+2*X)+(d-B)^2*((5-l)*(d+2*B)-3*(1-l)):=by
  unfold Dnum Rnum
  linear_combination 3*(x-X)*hx+3*(d-B)*hd

theorem separated_optimum (l X B x d:ℝ)
    (hx:X^2=2*l)(hd:(5-l)*B^2-2*(1-l)*B+l=0)
    (Xpos:0<X)(xnn:0≤x)(dnn:0≤d)(lp:l<5)
    (bp:0<2*(5-l)*B-3*(1-l)):
    Dnum x d-l*Rnum x d≤Dnum X B-l*Rnum X B ∧
      (Dnum x d-l*Rnum x d=Dnum X B-l*Rnum X B ↔ x=X ∧ d=B):=by
  have E:=separated_gap l X B x d hx hd
  have U:0<x+2*X:=by linarith
  have V:0<(5-l)*(d+2*B)-3*(1-l):=by
    have K:=mul_nonneg (sub_nonneg.mpr lp.le) dnn
    linarith only [K,bp]
  have A:=mul_nonneg (sq_nonneg (x-X)) U.le
  have C0:=mul_nonneg (sq_nonneg (d-B)) V.le
  refine ⟨by linarith only [E,A,C0],?_⟩
  constructor
  · intro K
    have Z:(x-X)^2*(x+2*X)=0:=by linarith only [E,A,C0,K]
    have W:(d-B)^2*((5-l)*(d+2*B)-3*(1-l))=0:=by linarith only [E,A,C0,K]
    have X0:(x-X)^2=0:=(mul_eq_zero.mp Z).resolve_right (ne_of_gt U)
    have D0:(d-B)^2=0:=(mul_eq_zero.mp W).resolve_right (ne_of_gt V)
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp X0),sub_eq_zero.mp (sq_eq_zero_iff.mp D0)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem denom_pos (x d:ℝ)(hx:0≤x)(hx':x≤1)(hd:0≤d)(hd':d≤1/2):0<Rnum x d:=by
  have A:=mul_nonneg (sq_nonneg d) (show 0≤3-d by linarith)
  unfold Rnum
  linarith only [hx',hd,A]

theorem sharp_from_root (l X B x d:ℝ)
    (hx:X^2=2*l)(hd:(5-l)*B^2-2*(1-l)*B+l=0)
    (Xpos:0<X)(Xle:X≤1)(Bnn:0≤B)(Ble:B≤1/2)(xnn:0≤x)(xle:x≤1)
    (dnn:0≤d)(dle:d≤1/2)(lp:l<5)(bp:0<2*(5-l)*B-3*(1-l))
    (root:Dnum X B-l*Rnum X B=0):
    Dnum x d/Rnum x d≤l ∧ (Dnum x d/Rnum x d=l ↔ x=X ∧ d=B):=by
  have O:=separated_optimum l X B x d hx hd Xpos xnn dnn lp bp
  have P0:=denom_pos x d xnn xle dnn dle
  constructor
  · apply (div_le_iff₀ P0).2
    linarith only [O.1,root]
  · rw [div_eq_iff (ne_of_gt P0)]
    constructor
    · intro E
      apply O.2.mp
      linarith only [E,root]
    · intro E
      have K:=O.2.mpr E
      linarith only [K,root]

#print axioms separated_gap
#print axioms separated_optimum
#print axioms sharp_from_root
end
end MathProofs.DiffuseTwoSure
