import MathProofs.OrderValueSharpGlobal.Core.ShoulderActual
import MathProofs.OrderValueSharpGlobal.Core.FlexibleCenteredConsequences
namespace SharpIntervals
open OrderValue OrderValueDyadic
noncomputable section

/-- All six terms of the normalized stability score are nonnegative. -/
theorem stabilityScore_ge_square_extra {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (hab : mu X≤mu Y) (hb : mu Y≤1) :
    (mu X-optimalA)^2≤stabilityScore X Y Z := by
  let a:=mu X
  let b:=mu Y
  have a0 : 0≤a := mu_nonneg X
  have b0 : 0≤b := mu_nonneg Y
  have A := cap_bounds X 1 zero_le_one
  have B := cap_bounds Y a a0
  have C := cap_bounds Z a a0
  have D := cap_bounds Z b b0
  have hW := cap_divided_difference X 0 b 1 b0 hb
  rw [cap_at_zero] at hW
  have W : 0≤cap X b-b*cap X 1 := by nlinarith only [hW]
  have E : 0≤b-cap Z b-(b/a)*(a-cap Z a) := by
    rcases eq_or_lt_of_le a0 with h|h
    · rw [←h,div_zero,zero_mul,sub_zero]
      exact sub_nonneg.mpr D.2.2
    · exact (sharp_cap_coordinates X Z h hab hb).2
  unfold stabilityScore
  dsimp only
  linarith only [A.1,B.2.2,C.2.2,W,E]

theorem shoulder_error_le_score {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (ha : 1/2≤mu X) (hab : mu X≤mu Y) (hb : mu Y≤1) :
    5*cap X 1+(mu X-cap Y (mu X))+2*(mu Y-cap Z (mu Y)) ≤
      5*stabilityScore X Y Z := by
  let a:=mu X
  let b:=mu Y
  have a0 : 0<a := by linarith
  have b0 : 0≤b := mu_nonneg Y
  have W := (sharp_cap_coordinates X Z a0 hab hb).1
  have D := (sharp_cap_coordinates X Z a0 hab hb).2
  have YY := (cap_bounds Y a a0.le).2.2
  have ZZ := (cap_bounds Z a a0.le).2.2
  have F : b/a≤2 := (div_le_iff₀ a0).2 (by linarith only [ha,hb])
  have G := mul_le_mul_of_nonneg_right F (sub_nonneg.mpr ZZ)
  unfold stabilityScore
  dsimp only
  nlinarith only [W,D,YY,ZZ,G,sq_nonneg (a-optimalA)]

/-- A new analytic estimate: closeness to the sharp gap forces the middle
mean to the moving shoulder value, up to the other observable deficits. -/
theorem shoulder_score_bound {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (ha : 1/2≤mu X) (ha' : mu X≤3/5) (hab : mu X≤mu Y) (hbc : mu Y≤mu Z) (hc : mu Z=1) :
    12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z) ≤
      -(14/8)*(mu X-optimalA)^2 - (1/2)*|mu Y-(1-mu X/2)| +
      5*stabilityScore X Y Z := by
  have hb : mu Y≤1 := hc ▸ hbc
  have H := shoulder_actual_bound X Y Z rfl rfl hc ha ha' hab hb
  have E := shoulder_error_le_score X Y Z ha hab hb
  linarith only [H,E]

/-- Conditional only on the same global root as the sharp ratio.
No extra covering search is needed for the middle mean. -/
theorem shoulder_near_optimal {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (hab : mu X≤mu Y) (hbc : mu Y≤mu Z) (hc : mu Z=1)
    (root : FlexibleCoverBox unit)
    (near : -(12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z)) <
      ((1:ℝ)/2^40)*(1/25)^2) :
    |mu Y-(1-mu X/2)| ≤
      2*(5*(2:ℝ)^40+1)*(-(12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z))) := by
  have hb : mu Y≤1 := hc ▸ hbc
  let g:=12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z)
  let a:=mu X
  have G := ordered_normalized_flexible_stability X Y Z hab hbc hc (flexible_cover_to_unit root)
  unfold stabilityConclusion at G
  change g≤-((1:ℝ)/2^40)*stabilityScore X Y Z at G
  have S := stabilityScore_ge_square_extra X Y Z hab hb
  have sq : (a-optimalA)^2 < (1/25:ℝ)^2 := by
    change -g < ((1:ℝ)/2^40)*(1/25)^2 at near
    norm_num at G near
    nlinarith only [G,near,S]
  have aclose : |a-optimalA| < (1:ℝ)/25 := by
    have H := sq_lt_sq.mp sq
    simpa only [abs_of_nonneg (by norm_num : (0:ℝ)≤1/25)] using H
  have A := candidate_opt_interval
  change (542998588:ℝ)/1000000000≤optimalA ∧ optimalA≤542998590/1000000000 at A
  have ha : 1/2≤a := by
    have H := (abs_lt.mp aclose).1
    linarith only [H,A.1]
  have ha' : a≤3/5 := by
    have H := (abs_lt.mp aclose).2
    linarith only [H,A.2]
  have T := shoulder_score_bound X Y Z ha ha' hab hbc hc
  change g≤-(14/8)*(a-optimalA)^2-(1/2)*|mu Y-(1-a/2)|+5*stabilityScore X Y Z at T
  change |mu Y-(1-a/2)|≤2*(5*(2:ℝ)^40+1)*(-g)
  norm_num at G T ⊢
  nlinarith only [G,T,sq_nonneg (a-optimalA)]

#print axioms stabilityScore_ge_square_extra
#print axioms shoulder_error_le_score
#print axioms shoulder_score_bound
#print axioms shoulder_near_optimal
end
end SharpIntervals
