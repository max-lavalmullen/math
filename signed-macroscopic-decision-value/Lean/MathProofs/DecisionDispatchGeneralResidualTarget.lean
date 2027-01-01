import MathProofs.DecisionDispatchIIDWalk
import MathProofs.DecisionDispatchFourthTailLimits
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I:Type} [Fintype I] [DecidableEq I]
def generalTailMass (s:ℕ) (w:I→ℝ) (n:ℕ):ℝ:=∑ i,w i/(n:ℝ)^s
def normalizedIIDMoment (n j:ℕ):ℝ:=∑ x:Fin n→Bool,uniformFacts x*(normalizedFact x)^(2*j)
def generalResidualTarget (s j:ℕ) (w θ:I→ℝ) (n:ℕ):ℝ:=
  (normalizedIIDMoment n j-mixtureMoment w θ (2*j) n*(1/(n:ℝ))^(s-j))/(1-generalTailMass s w n)
theorem general_tail_mass_zero (s:ℕ) (hs:0<s) (w:I→ℝ):
    Tendsto (generalTailMass s w) atTop (𝓝 0):=by
  have H:= (nat_real_inv_zero.pow s).const_mul (∑ i,w i)
  rw [zero_pow (by omega : s≠0),mul_zero] at H
  apply H.congr
  intro n
  unfold generalTailMass
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [one_div,inv_pow,div_eq_mul_inv]
theorem normalized_iid_moment_limit (s j:ℕ) (hj:j≤s):
    Tendsto (fun n=>normalizedIIDMoment n j) atTop (𝓝 (hermiteWalk (s+1) (2*j) 0:ℝ)):=by
  have H:=normalized_iid_even_limit j
  have E:=real_weighted_walk_cutoff (j+1) (s+1) (fun i=>(i:ℝ)) (2*j) 0 (by omega) (by omega) (by omega) (by omega)
  rw [real_weighted_hermite,real_weighted_hermite] at E
  rw [E]
  exact H
/-- Strictly subcritical macroscopic mass reduces only the top
normalized residual moment; all lower limits remain Hermite moments. -/
theorem general_residual_target_limit (s j:ℕ) (hs:0<s) (hj:j≤s)
    (w θ:I→ℝ) (hθ:∀ i,0≤θ i) (hθ1:∀ i,θ i≤1):
    Tendsto (generalResidualTarget s j w θ) atTop
      (𝓝 ((hermiteWalk (s+1) (2*j) 0:ℝ)-(if j=s then ∑ i,w i*(θ i)^(2*s) else 0))):=by
  have M:=normalized_iid_moment_limit s j hj
  have P:=mixture_moment_limit w θ hθ hθ1 (2*j)
  have Z:=general_tail_mass_zero s hs w
  have D: Tendsto (fun n=>1-generalTailMass s w n) atTop (𝓝 (1:ℝ)):=by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub Z
  by_cases eq:j=s
  · subst j
    simp only [if_true]
    have H:=(M.sub P).div D one_ne_zero
    simp only [div_one] at H
    apply H.congr
    intro n
    simp [generalResidualTarget]
  · have Q:=nat_real_inv_zero.pow (s-j)
    rw [zero_pow (by omega : s-j≠0)] at Q
    have T:=P.mul Q
    rw [mul_zero] at T
    simpa only [generalResidualTarget,if_neg eq,sub_zero,div_one] using (M.sub T).div D one_ne_zero
#print axioms general_tail_mass_zero
#print axioms normalized_iid_moment_limit
#print axioms general_residual_target_limit
end
end DecisionDispatch
