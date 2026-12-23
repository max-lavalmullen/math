import MathProofs.OrderValueSharpGlobal.Core.ShoulderSlackStability
namespace SharpIntervals
open OrderValue OrderValueDyadic
open scoped BigOperators
open Finset
noncomputable section

theorem shoulder_stop_lip {n : ℕ} (X : Law n) (s t : ℝ) :
    stop X s≤stop X t+|s-t| := by
  rcases le_total s t with H|H
  · exact (stop_mono X H).trans (le_add_of_nonneg_right (abs_nonneg _))
  · have C := (cap_steps X t s H).1
    unfold cap at C
    rw [abs_of_nonneg (sub_nonneg.mpr H)]
    linarith only [C]

theorem shoulder_abs_deviation {n : ℕ} (Z : Law n) (hZ : mu Z=1) :
    (∑ i,Z.p i*|Z.x i-1|)=2*(stop Z 1-1) := by
  have P (x : ℝ) : |x-1|=2*max x 1-x-1 := by
    rcases le_total x 1 with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left h]; ring
  simp only [P,mul_sub,mul_comm (Z.p _) 2,←mul_assoc,sum_sub_distrib,←mul_sum,mul_one,Z.mass]
  simp only [mul_assoc,←mul_sum]
  change 2*stop Z 1-mu Z-1=_
  rw [hZ]
  ring

/-- In a normalized near-optimal finite sequence, the highest-mean offer
concentrates in L1 at the sure value 1. This is stronger than mean stability. -/
theorem shoulder_highest_l1 {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (hab : mu X≤mu Y) (hbc : mu Y≤mu Z) (hc : mu Z=1)
    (root : FlexibleCoverBox unit)
    (near : -(12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z)) <
      ((1:ℝ)/2^40)*(1/25)^2) :
    (∑ i,Z.p i*|Z.x i-1|) ≤
      (541*(2:ℝ)^40+124)*(-(12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z))) := by
  let a:=mu X
  let b:=mu Y
  let p:=cap X 1
  let x:=cap X b
  let y:=cap Y a
  let z:=cap Z a
  let u:=cap Y 1
  let v:=cap Z b
  let r₂:=sharpRowTent Y 1 a p z/a
  let r₃:=sharpRowTent Z b a x y/a
  let P₁:=sharpRowStop X 1 b u v-(a+1+(b-u)/2-2*p)
  let P₂:=sharpRowStop Y 1 a p z-(1+a/2-p/2)
  let P₃:=sharpRowStop Z b a x y-1
  let L:=b-a+(a-y)+p/2-(1-a/2)*r₂
  let E:=b-u-(a/2)*r₂+p/2
  let U:=1-r₃
  let g:=12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z)
  have S := shoulder_slacks_near_optimal X Y Z hab hbc hc root near
  dsimp only at S
  change 0≤L ∧ 0≤E ∧ 0≤P₁ ∧ 0≤P₂ ∧ 0≤P₃ ∧ 0≤U ∧
    L+E+P₁+P₂+P₃+U≤20*(13*(2:ℝ)^40+3)*(-g) at S
  rcases S with ⟨L0,E0,P10,P20,P30,U0,S⟩
  have P3 : P₃≤20*(13*(2:ℝ)^40+3)*(-g) := by linarith only [L0,E0,P10,P20,U0,S]
  have A := shoulder_near_optimal X Y Z hab hbc hc root near
  change |b-(1-a/2)|≤2*(5*(2:ℝ)^40+1)*(-g) at A
  have hb : b≤1 := hc ▸ hbc
  have a0 : 0≤a := mu_nonneg X
  have b0 : 0≤b := mu_nonneg Y
  have X0 : 0≤x := (cap_bounds X b b0).1
  have P0 : 0≤p := (cap_bounds X 1 zero_le_one).1
  have Xp : x≤p := (cap_steps X b 1 hb).1
  have YA : y≤a := (cap_bounds Y a a0).2.2
  have ZA : z≤a := (cap_bounds Z a a0).2.2
  have W := cap_divided_difference X 0 b 1 b0 hb
  rw [cap_at_zero] at W
  have W0 : 0≤x-b*p := by dsimp [p,x]; nlinarith only [W]
  have D0 : 0≤b-v-(b/a)*(a-z) := by
    rcases eq_or_lt_of_le a0 with h|h
    · rw [←h,div_zero,zero_mul,sub_zero]
      exact sub_nonneg.mpr (cap_bounds Z b b0).2.2
    · exact (sharp_cap_coordinates X Z h hab hb).2
  have sp : p+(a-y)≤stabilityScore X Y Z := by
    unfold stabilityScore
    dsimp only
    linarith only [W0,D0,ZA,sq_nonneg (a-optimalA)]
  have G := ordered_normalized_flexible_stability X Y Z hab hbc hc (flexible_cover_to_unit root)
  unfold stabilityConclusion at G
  change g≤-((1:ℝ)/2^40)*stabilityScore X Y Z at G
  let M:=b+(a-(x+y)/2)
  have Mbound : |M-1|≤|b-(1-a/2)|+(p+(a-y))/2 := by
    dsimp [M]
    apply abs_le.mpr
    constructor
    · have h := neg_le_abs (b-(1-a/2))
      linarith only [h,Xp,YA]
    · have h := le_abs_self (b-(1-a/2))
      linarith only [h,X0,P0]
  have H := shoulder_stop_lip Z 1 M
  rw [abs_sub_comm] at H
  have HE : stop Z M=P₃+1 := by dsimp [M,P₃,sharpRowStop]; ring
  rw [HE] at H
  rw [shoulder_abs_deviation Z hc]
  change 2*(stop Z 1-1)≤(541*(2:ℝ)^40+124)*(-g)
  norm_num at P3 A G ⊢
  nlinarith only [P3,A,sp,G,Mbound,H]

#print axioms shoulder_stop_lip
#print axioms shoulder_abs_deviation
#print axioms shoulder_highest_l1
end
end SharpIntervals
