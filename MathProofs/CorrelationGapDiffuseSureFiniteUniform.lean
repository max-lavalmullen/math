import MathProofs.CorrelationGapDiffuseSureFiniteBounds
namespace MathProofs.DiffuseTwoSure
noncomputable section
set_option maxHeartbeats 0

def finiteCorrection (x d:ℝ):ℝ:=(D2 x d-D3 x d/R3 x d*R2 x d)/R3 x d

theorem finite_uniform_second_order (k x d a b c:ℝ)
    (K:1≤k)
    (X:0≤x)(X1:x≤1)(D:0≤d)(D1h:d≤1)
    (A:0≤a)(A1:a≤1)(B:0≤b)(B1:b≤1)(C:0≤c)(C1:c≤1):
    |finiteDclosed k x d a b c/finiteRclosed k x d a-
      D3 x d/R3 x d-(1/k)*finiteCorrection x d|≤60200/k^2:=by
  obtain ⟨H3,H2,P,Q0,Q8,H1,H0,R10,R16,R00,R01⟩:=
    finite_coefficient_bounds x d a b c X X1 D D1h A A1 B B1 C C1
  let t:ℝ:=1/k
  let e:ℝ:=D1 x d a b c*t^2+D0 a b c*t^3
  let f:ℝ:=R1 x d a*t^2+R0 a*t^3
  have KP:0 < k:=by linarith
  have T:0≤t:=by dsimp [t];positivity
  have T1:t≤1:=by dsimp [t];exact (div_le_iff₀ KP).2 (by simpa using K)
  have T3:t^3≤t^2:=by nlinarith only [mul_le_mul_of_nonneg_right T1 (sq_nonneg t)]
  have PP:0 < R3 x d:=by linarith
  have FF:0≤f:=by dsimp [f];positivity
  have FQ:1/2≤R3 x d+t*R2 x d+f:=by linarith only [P,mul_nonneg T Q0,FF]
  have Hratio:|D3 x d/R3 x d|≤4:=by
    rw [abs_div,abs_of_pos PP]
    apply (div_le_iff₀ PP).2
    linarith only [P,H3]
  have HQ:|R2 x d|≤8:=by rwa [abs_of_nonneg Q0]
  have HC:|finiteCorrection x d|≤100:=by
    unfold finiteCorrection
    rw [abs_div,abs_of_pos PP]
    apply (div_le_iff₀ PP).2
    have E:|D3 x d/R3 x d*R2 x d|≤32:=by
      rw [abs_mul]
      calc
        |D3 x d/R3 x d| * |R2 x d|≤4*8:=mul_le_mul Hratio HQ (abs_nonneg _) (by norm_num)
        _=32:=by norm_num
    have G:=abs_sub (D2 x d) (D3 x d/R3 x d*R2 x d)
    linarith only [G,H2,E,P]
  have EH:|e|≤100*t^2:=by
    dsimp [e]
    calc
      |D1 x d a b c*t^2+D0 a b c*t^3|≤|D1 x d a b c*t^2| + |D0 a b c*t^3|:=abs_add_le _ _
      _≤5*t^2+3*t^3:=by rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t),abs_of_nonneg (by positivity:0≤t^3)];gcongr
      _≤100*t^2:=by nlinarith only [T3,sq_nonneg t]
  have FH:|f|≤100*t^2:=by
    rw [abs_of_nonneg FF]
    dsimp [f]
    have I:=mul_le_mul_of_nonneg_right R16 (sq_nonneg t)
    have J:=mul_le_mul_of_nonneg_right R01 (show 0≤t^3 by positivity)
    nlinarith only [I,J,T3,sq_nonneg t]
  have G:=quotient_uniform_second_order (D3 x d) (D2 x d) (R3 x d) (R2 x d) e f t 100 (1/2)
    T T1 (by norm_num) (by norm_num) P FQ (Hratio.trans (by norm_num)) HC (HQ.trans (by norm_num)) EH FH
  have ID:finiteDclosed k x d a b c/finiteRclosed k x d a=
    (D3 x d+t*D2 x d+e)/(R3 x d+t*R2 x d+f):=by
    rw [finite_D_expansion,finite_R_expansion]
    dsimp [t,e,f]
    have Z:k≠0:=ne_of_gt KP
    field_simp [Z]
    <;> ring
  rw [ID]
  change |(D3 x d+t*D2 x d+e)/(R3 x d+t*R2 x d+f)-D3 x d/R3 x d-t*finiteCorrection x d|≤_
  have E:(100+3*(100:ℝ)^2)*t^2/(1/2)=60200/k^2:=by
    dsimp [t];field_simp [ne_of_gt KP] <;> ring
  rw [← E]
  exact G

#print axioms finite_uniform_second_order
end
end MathProofs.DiffuseTwoSure
