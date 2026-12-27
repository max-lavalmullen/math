import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace MathProofs.CorrelationGapBlockThreeSharp
noncomputable section
set_option maxHeartbeats 1500000

def w (L:ℝ):ℝ:=49/(54*L)
def b (L:ℝ):ℝ:=7*(5*L+3)/(108*L*(2*L+3))
def c (L:ℝ):ℝ:=7*L/(54*(2*L+3))
def d (L:ℝ):ℝ:=(101*L-105)/(108*L)
def low (L:ℝ):ℝ:=1/3-1/L

theorem weights_nonneg (L:ℝ)(h:21≤L):
    0≤w L ∧ 0≤b L ∧ 0≤c L ∧ 0≤d L:=by
  unfold w b c d
  constructor
  · positivity
  constructor
  · positivity
  constructor
  · positivity
  · exact div_nonneg (by linarith) (by positivity)

theorem weight_mass (L:ℝ)(h:21≤L):w L+b L+c L+d L=1:=by
  have P:L≠0:=by linarith
  have Q:2*L+3≠0:=by linarith
  unfold w b c d
  field_simp [P,Q]
  <;> ring

theorem weight_first (L:ℝ)(h:21≤L):
    (w L/3)*(6/7)+b L+c L*low L+d L*(1/3)=1/3:=by
  have P:L≠0:=by linarith
  have Q:2*L+3≠0:=by linarith
  unfold w b c d low
  field_simp [P,Q]
  <;> ring

theorem weight_second (L:ℝ)(h:21≤L):
    (w L/3)*(6/7)^2+b L+c L*(low L)^2+d L*(1/3)^2=1/9+2/(9*L):=by
  have P:L≠0:=by linarith
  have Q:2*L+3≠0:=by linarith
  unfold w b c d low
  field_simp [P,Q]
  <;> ring

theorem weight_cross (L:ℝ)(h:21≤L):
    b L+c L*(low L)^2+d L*(1/3)^2=1/9:=by
  have P:L≠0:=by linarith
  have Q:2*L+3≠0:=by linarith
  unfold b c d low
  field_simp [P,Q]
  <;> ring

theorem weight_coverage (L:ℝ)(h:21≤L):
    w L*(6/7)+b L+c L*(1-(1-low L)^3)+d L*(19/27)=
      19/27+49/(486*L)-7/(162*L^2):=by
  have P:L≠0:=by linarith
  have Q:2*L+3≠0:=by linarith
  unfold w b c d low
  field_simp [P,Q]
  <;> ring

#print axioms weight_mass
#print axioms weight_first
#print axioms weight_second
#print axioms weight_cross
#print axioms weight_coverage
end
end MathProofs.CorrelationGapBlockThreeSharp
