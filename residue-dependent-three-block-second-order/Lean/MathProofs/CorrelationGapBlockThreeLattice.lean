import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace MathProofs.CorrelationGapBlockThreeLattice
noncomputable section

def Q (x y z:ℝ):ℝ:=(49/324)*(x^2+y^2+z^2)+(23/324)*(x*y+y*z+z*x)

theorem integer_adjacent (k:ℤ):0≤(k:ℝ)*((k:ℝ)-1):=by
  by_cases H:k≤0
  · have K:(k:ℝ)≤0:=by exact_mod_cast H
    exact mul_nonneg_of_nonpos_of_nonpos K (by linarith)
  · have K:1≤(k:ℝ):=by exact_mod_cast (show 1≤k by omega)
    exact mul_nonneg (by linarith) (by linarith)

theorem integer_negative_adjacent (k:ℤ):0≤(k:ℝ)*((k:ℝ)+1):=by
  have H:=integer_adjacent (-k)
  push_cast at H
  nlinarith only [H]

theorem lattice_zero (a b c:ℤ):
    -(49/324)*((a:ℝ)+b+c)≤Q a b c:=by
  have A:=integer_negative_adjacent a
  have B:=integer_negative_adjacent b
  have C:=integer_negative_adjacent c
  have S:=integer_negative_adjacent (a+b+c)
  push_cast at S
  unfold Q
  nlinarith only [A,B,C,S]

theorem lattice_one (a b c:ℤ):
    25/324+(1/324)*((a:ℝ)+b+c-1)≤Q ((a:ℝ)-1/3) ((b:ℝ)-1/3) ((c:ℝ)-1/3):=by
  have A:=integer_adjacent a
  have B:=integer_adjacent b
  have C:=integer_adjacent c
  have S:=integer_negative_adjacent (a+b+c-1)
  push_cast at S
  unfold Q
  nlinarith only [A,B,C,S]

theorem lattice_two (a b c:ℤ):
    25/324-(2/27)*((a:ℝ)+b+c-2)≤Q ((a:ℝ)-2/3) ((b:ℝ)-2/3) ((c:ℝ)-2/3):=by
  have A:=integer_adjacent a
  have B:=integer_adjacent b
  have C:=integer_adjacent c
  have S:=integer_negative_adjacent (a+b+c-2)
  push_cast at S
  unfold Q
  nlinarith only [A,B,C,S]

theorem lattice_exact_values:
    (7/36:ℝ)*Q (-1) 0 0+(29/36)*Q 0 0 0=343/11664 ∧
    (7/36:ℝ)*Q (-1/3) (-1/3) (-1/3)+(29/36)*Q (2/3) (-1/3) (-1/3)=893/11664 ∧
    (7/36:ℝ)*Q (1/3) (-2/3) (-2/3)+(29/36)*Q (1/3) (1/3) (-2/3)=89/972:=by
  norm_num [Q]

def R (s x y z:ℝ):ℝ:=s*(x+y+z)-(7*s/24)*(x^2+y^2+z^2)-(29*s/24)*(x*y+y*z+z*x)

theorem R_contacts (s:ℝ):
    R s 0 0 0=0 ∧ R s (11/21) (-1/3) (-1/3)=0 ∧
      R s (2/3) (2/3) (2/3)=0:=by
  unfold R
  constructor
  · ring
  constructor <;> ring

#print axioms lattice_zero
#print axioms lattice_one
#print axioms lattice_two
#print axioms lattice_exact_values
#print axioms R_contacts
end
end MathProofs.CorrelationGapBlockThreeLattice
