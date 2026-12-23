import MathProofs.OrderValueSharpGlobal.Core.ShoulderActualSlacks
import MathProofs.OrderValueSharpGlobal.Core.ShoulderStability
namespace SharpIntervals
open OrderValue OrderValueDyadic
noncomputable section

/-- All six row slacks must vanish at a near-extremizer, not merely the
earlier cap score.  This estimate is conditional only on the full root. -/
theorem shoulder_slacks_near_optimal {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (hab : mu X≤mu Y) (hbc : mu Y≤mu Z) (hc : mu Z=1)
    (root : FlexibleCoverBox unit)
    (near : -(12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z)) <
      ((1:ℝ)/2^40)*(1/25)^2) :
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
    0≤L ∧ 0≤E ∧ 0≤P₁ ∧ 0≤P₂ ∧ 0≤P₃ ∧ 0≤U ∧
    L+E+P₁+P₂+P₃+U ≤
      20*(13*(2:ℝ)^40+3)*(-(12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z))) := by
  dsimp only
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
  have hb : b≤1 := hc ▸ hbc
  have G := ordered_normalized_flexible_stability X Y Z hab hbc hc (flexible_cover_to_unit root)
  unfold stabilityConclusion at G
  change g≤-((1:ℝ)/2^40)*stabilityScore X Y Z at G
  have S := stabilityScore_ge_square_extra X Y Z hab hb
  have sq : (a-optimalA)^2 < (1/25:ℝ)^2 := by
    change -g < ((1:ℝ)/2^40)*(1/25)^2 at near
    norm_num at G near
    nlinarith only [G,near,S]
  have aclose : |a-optimalA| < (1:ℝ)/25 := by
    simpa only [abs_of_nonneg (by norm_num : (0:ℝ)≤1/25)] using sq_lt_sq.mp sq
  have A := candidate_opt_interval
  change (542998588:ℝ)/1000000000≤optimalA ∧ optimalA≤542998590/1000000000 at A
  have ha : 1/2≤a := by
    linarith only [(abs_lt.mp aclose).1,A.1]
  have ha' : a≤3/5 := by
    linarith only [(abs_lt.mp aclose).2,A.2]
  have K := candidate_k_interval
  change 1769950275/10000000000≤exactK ∧ exactK≤1769950277/10000000000 at K
  have K0 : 0≤exactK := by linarith only [K.1]
  have K1 : exactK≤1/5 := by linarith only [K.2]
  have qK : (1:ℝ)/20≤exactK/2 := by linarith only [K.1]
  have qK' : (1:ℝ)/20≤exactK := by linarith only [K.1]
  have B := shoulder_actual_slacks X Y Z rfl rfl hc ha ha' hab hb
  dsimp only at B
  change 0≤L ∧ 0≤E ∧ 0≤P₁ ∧ 0≤P₂ ∧ 0≤P₃ ∧ 0≤U ∧
    g+shoulderSlope a exactK*L+(exactK/2)*E+exactK*(P₁+P₂+P₃)+a*U ≤
       shoulderBase a exactK+shoulderSlope a exactK*(b-(1-a/2))+3*p+(a-y) at B
  rcases B with ⟨L0,E0,P10,P20,P30,U0,B⟩
  have AA := shoulderSlope_bounds ha ha' K0 K1
  have AL := mul_le_mul_of_nonneg_right (show (1:ℝ)/20≤shoulderSlope a exactK by linarith only [AA.1]) L0
  have AE := mul_le_mul_of_nonneg_right qK E0
  have AP := mul_le_mul_of_nonneg_right qK' (show 0≤P₁+P₂+P₃ by linarith only [P10,P20,P30])
  have AU := mul_le_mul_of_nonneg_right (show (1:ℝ)/20≤a by linarith only [ha]) U0
  have BL := shoulder_exact_baseline ha ha'
  have BL0 : shoulderBase a exactK≤0 := by nlinarith only [BL,sq_nonneg (a-optimalA)]
  have Ad : shoulderSlope a exactK*(b-(1-a/2))≤|b-(1-a/2)| := by
    calc
      _ ≤ shoulderSlope a exactK*|b-(1-a/2)| := mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith only [AA.1])
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right AA.2 (abs_nonneg (b-(1-a/2)))
  have mid := shoulder_near_optimal X Y Z hab hbc hc root near
  change |b-(1-a/2)|≤2*(5*(2:ℝ)^40+1)*(-g) at mid
  have a0 : 0<a := by linarith
  have W := (sharp_cap_coordinates X Z a0 hab hb).1
  have D := (sharp_cap_coordinates X Z a0 hab hb).2
  have YY := (cap_bounds Y a a0.le).2.2
  have ZZ := (cap_bounds Z a a0.le).2.2
  have Err : 3*p+(a-y)≤3*stabilityScore X Y Z := by
    unfold stabilityScore
    dsimp only
    nlinarith only [W,D,YY,ZZ,sq_nonneg (a-optimalA)]
  refine ⟨L0,E0,P10,P20,P30,U0,?_⟩
  change L+E+P₁+P₂+P₃+U≤20*(13*(2:ℝ)^40+3)*(-g)
  norm_num at G mid ⊢
  nlinarith only [G,mid,BL0,Ad,Err,AL,AE,AP,AU,B]

#print axioms shoulder_slacks_near_optimal
end
end SharpIntervals
