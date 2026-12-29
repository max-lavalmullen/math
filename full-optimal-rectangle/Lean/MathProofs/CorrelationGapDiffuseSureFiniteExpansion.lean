import Mathlib
namespace MathProofs.DiffuseTwoSure
noncomputable section
set_option maxHeartbeats 0

/-- Arithmetic progression expressions for A_k and B_k, with the
fractional parts left symbolic. Their first two asymptotic coefficients
are independent of these fractional parts. -/
def Aclosed (k y a:ℝ):ℝ:=
  let n:=k*(1-y)+a
  n*(n+1)*(n+2)/6-a*n*(n+1)/2
def Bclosed (k d b:ℝ):ℝ:=
  let p:=2*k*d-b
  let n:=k-p
  ((p+1)*(n*(n+1)/2-b*n)+n*(n+1)*(2*n+1)/6-b*n*(n+1)/2)/2
def finiteDclosed (k x d a b c:ℝ):ℝ:=Aclosed k d a-Bclosed k d b-Aclosed k (1-x) c
def finiteRclosed (k x d a:ℝ):ℝ:=(k+1)*(k+2)*k*(3/2-x+d)+Aclosed k d a

def D3 (x d:ℝ):ℝ:=(3*d^2-5*d^3-x^3)/6
def D2 (x d:ℝ):ℝ:=(d-d^2-x^2)/2
def R3 (x d:ℝ):ℝ:=(10-6*x+3*d+3*d^2-d^3)/6
def R2 (x d:ℝ):ℝ:=(d^2+4*d-6*x+10)/2
def D1 (x d a b c:ℝ):ℝ:=
  (3*a^2*d-3*a^2-3*a*d+3*a+3*b^2*d-3*b*d+3*c^2*x-3*c*x+2*d-2*x)/6
def D0 (a b c:ℝ):ℝ:=-(2*a^3-2*a+b^3-3*b^2+2*b-2*c^3+2*c)/6
def R1 (x d a:ℝ):ℝ:=-(-3*a^2*d+3*a^2+3*a*d-3*a-10*d+12*x-20)/6
def R0 (a:ℝ):ℝ:= -a*(a-1)*(a+1)/3

theorem finite_D_expansion (k x d a b c:ℝ):
    finiteDclosed k x d a b c=k^3*D3 x d+k^2*D2 x d+k*D1 x d a b c+D0 a b c:=by
  unfold finiteDclosed Aclosed Bclosed D3 D2 D1 D0
  ring

theorem finite_R_expansion (k x d a:ℝ):
    finiteRclosed k x d a=k^3*R3 x d+k^2*R2 x d+k*R1 x d a+R0 a:=by
  unfold finiteRclosed Aclosed R3 R2 R1 R0
  ring

/-- The first-order coefficient numerator is positive at the narrow
critical-point box for the sharp diffuse loss. -/
theorem correction_positive (x d l:ℝ)
    (xl:(17128/100000:ℝ)≤x)(xh:x≤(17135/100000:ℝ))
    (dl:(38769/100000:ℝ)≤d)(dh:d≤(38771/100000:ℝ))
    (ll:(1467/100000:ℝ)≤l)(lh:l≤(1468/100000:ℝ)):
    0<D2 x d-l*R2 x d:=by
  have HX:x^2≤(17135/100000:ℝ)^2:=by gcongr <;> positivity
  have HD:d^2≤(38771/100000:ℝ)^2:=by gcongr <;> positivity
  have Rbound:R2 x d≤((38771/100000:ℝ)^2+4*(38771/100000)-6*(17128/100000)+10)/2:=by
    unfold R2
    linarith only [HD,dh,xl]
  have RP:0≤((38771/100000:ℝ)^2+4*(38771/100000)-6*(17128/100000)+10)/2:=by norm_num
  have LP:0≤l:=by linarith
  have M:=mul_le_mul_of_nonneg_left Rbound LP
  have N:=mul_le_mul_of_nonneg_right lh RP
  unfold D2
  linarith only [M,N,HX,HD,dl]

#print axioms finite_D_expansion
#print axioms finite_R_expansion
#print axioms correction_positive
end
end MathProofs.DiffuseTwoSure
