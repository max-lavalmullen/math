import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Field
namespace MathProofs.CorrelationGapBlockThreeSecondWeights
noncomputable section
set_option maxHeartbeats 1500000

def a1 (a:ℝ):ℝ:=(1-a)*(3-a)
def b1 (t:ℝ):ℝ:=2+t
def a2 (t a eD:ℝ):ℝ:=a^2-eD*t^2*(3-a)/2
def b2 (t eC eD:ℝ):ℝ:=t*(eC-eD-eD*t/2)
def det (t a eC eD:ℝ):ℝ:=a2 t a eD*b1 t-a1 a*b2 t eC eD
def v (t eD:ℝ):ℝ:=2/3-eD*t

def alpha (t a eC eD:ℝ):ℝ:=(v t eD*b1 t-(2/3)*b2 t eC eD)/det t a eC eD
def central (t a eC eD:ℝ):ℝ:=((2/3)*a2 t a eD-v t eD*a1 a)/det t a eC eD
def beta (t a eC eD:ℝ):ℝ:=(central t a eC eD+(1-a)*alpha t a eC eD)/2
def centralHigh (t a eC eD:ℝ):ℝ:=1-t*(alpha t a eC eD+beta t a eC eD)-central t a eC eD

theorem solve_first (t a eC eD:ℝ)(h:det t a eC eD≠0):
    a1 a*alpha t a eC eD+b1 t*central t a eC eD=2/3:=by
  unfold alpha central
  field_simp [h]
  unfold det
  ring

theorem solve_second (t a eC eD:ℝ)(h:det t a eC eD≠0):
    a2 t a eD*alpha t a eC eD+b2 t eC eD*central t a eC eD=v t eD:=by
  unfold alpha central
  field_simp [h]
  unfold det
  ring

theorem second_weights_mass (t a eC eD:ℝ):
    t*alpha t a eC eD+t*beta t a eC eD+central t a eC eD+centralHigh t a eC eD=1:=by
  unfold centralHigh
  ring

theorem centered_sum_moment (t a eC eD:ℝ):
    (a-1)*(t*alpha t a eC eD)+2*(t*beta t a eC eD)-t*central t a eC eD=0:=by
  unfold beta
  ring

theorem centered_sum_square_moment (t a eC eD:ℝ)(h:det t a eC eD≠0):
    (a-1)^2*(t*alpha t a eC eD)+4*(t*beta t a eC eD)+t^2*central t a eC eD=2*t/3:=by
  have H:=congrArg (fun x:ℝ=>t*x) (solve_first t a eC eD h)
  unfold a1 b1 at H
  unfold beta
  nlinarith only [H]

theorem dispersion_moment (t a eC eD:ℝ)(h:det t a eC eD≠0):
    a^2*(t*alpha t a eC eD)+t^2*(eC*central t a eC eD+eD*centralHigh t a eC eD)=2*t/3:=by
  have H:=congrArg (fun x:ℝ=>t*x) (solve_second t a eC eD h)
  unfold a2 b2 v at H
  unfold centralHigh beta
  nlinarith only [H]

theorem limiting_weights (eC eD:ℝ):
    alpha 0 (6/7) eC eD=49/54 ∧ beta 0 (6/7) eC eD=35/216 ∧
    central 0 (6/7) eC eD=7/36 ∧ centralHigh 0 (6/7) eC eD=29/36:=by
  norm_num [alpha,beta,central,centralHigh,det,a1,b1,a2,b2,v]
  <;> ring

#print axioms centered_sum_square_moment
#print axioms dispersion_moment
#print axioms limiting_weights
end
end MathProofs.CorrelationGapBlockThreeSecondWeights
