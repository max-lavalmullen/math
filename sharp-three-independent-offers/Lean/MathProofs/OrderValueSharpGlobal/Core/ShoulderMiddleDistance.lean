import MathProofs.OrderValueSharpGlobal.Core.ShoulderMiddlePoint
namespace SharpIntervals
open OrderValue OrderValueDyadic
open scoped BigOperators
open Finset
noncomputable section

theorem shoulder_tent_lip {n : ℕ} (X : Law n) (l h l' h' : ℝ) :
    tentMean X l h≤tentMean X l' h'+4*(|l-l'|+|h-h'|) := by
  have A := shoulder_stop_lip X l l'
  have B := shoulder_stop_lip X h h'
  have C := shoulder_stop_lip X ((l'+h')/2) ((l+h)/2)
  rw [abs_sub_comm] at C
  have D : |(l+h)/2-(l'+h')/2|≤(|l-l'|+|h-h'|)/2 := by
    rw [show (l+h)/2-(l'+h')/2=((l-l')+(h-h'))/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  unfold tentMean
  linarith only [A,B,C,D]

theorem shoulder_middle_distance_panel {n : ℕ} (Y : Law n) {a : ℝ}
    (ha : 1/2≤a) (ha' : a≤3/5) :
    let c:=1+a/2
    (∑ i,Y.p i*min |Y.x i-a| |Y.x i-c|) ≤
      a-cap Y a+(stop Y c-c)+(cap Y 1-cap Y a)/(1-a)-
        tentMean Y 1 (1+a)/a := by
  dsimp only
  let c:=1+a/2
  have point (t : ℝ) :
      min |t-a| |t-c|≤a-min t a+(max t c-c)+(min t 1-min t a)/(1-a)-tent t 1 (1+a)/a := by
    have H := (shoulder_middle_point (t:=t) ha ha').2
    have A : max 0 (a-t)=a-min t a := by
      rcases le_total t a with h|h
      · rw [max_eq_right (sub_nonneg.mpr h),min_eq_left h]
      · rw [max_eq_left (sub_nonpos.mpr h),min_eq_right h,sub_self]
    have B : max 0 (t-c)=max t c-c := by
      rcases le_total t c with h|h
      · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right h,sub_self]
      · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left h]
    change min |t-a| |t-c|≤max 0 (a-t)+max 0 (t-c)+((min t 1-min t a)/(1-a)-tent t 1 (1+a)/a) at H
    rw [A,B] at H
    linarith only [H]
  have H := sum_le_sum (s:=univ) (fun (i : Fin n) _ => mul_le_mul_of_nonneg_left (point (Y.x i)) (Y.pp i))
  have C : (∑ i,Y.p i*(a-min (Y.x i) a+(max (Y.x i) c-c)+
    (min (Y.x i) 1-min (Y.x i) a)/(1-a)-tent (Y.x i) 1 (1+a)/a)) =
      a-cap Y a+(stop Y c-c)+(cap Y 1-cap Y a)/(1-a)-tentMean Y 1 (1+a)/a := by
    rw [cap_eq_min,cap_eq_min,tentMean_eq]
    unfold stop
    simp only [div_eq_mul_inv,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,mul_assoc]
    simp only [← mul_assoc,←sum_mul,Y.mass,one_mul]
    simp only [mul_sub,sum_sub_distrib]
  change (∑ i,Y.p i*min |Y.x i-a| |Y.x i-c|)≤_
  rw [C] at H
  exact H

/-- All near-optimal middle laws approach the two-point shoulder support.
The proof uses the actual tent and cutoff slack, not an assumed two-point law. -/
theorem shoulder_middle_distance {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (hab : mu X≤mu Y) (hbc : mu Y≤mu Z) (hc : mu Z=1)
    (root : FlexibleCoverBox unit)
    (near : -(12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z)) <
      ((1:ℝ)/2^40)*(1/25)^2) :
    (∑ i,Y.p i*min |Y.x i-mu X| |Y.x i-(1+mu X/2)|) ≤
      (789*(2:ℝ)^40+180)*(-(12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z))) := by
  let a:=mu X
  let b:=mu Y
  let c:=1+a/2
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
  have hb : b≤1 := hc ▸ hbc
  have G := ordered_normalized_flexible_stability X Y Z hab hbc hc (flexible_cover_to_unit root)
  unfold stabilityConclusion at G
  change g≤-((1:ℝ)/2^40)*stabilityScore X Y Z at G
  have sq : (a-optimalA)^2 < (1/25:ℝ)^2 := by
    change -g < ((1:ℝ)/2^40)*(1/25)^2 at near
    have T := stabilityScore_ge_square_extra X Y Z hab hb
    norm_num at G near
    nlinarith only [G,near,T]
  have aclose : |a-optimalA| < (1:ℝ)/25 := by
    simpa only [abs_of_nonneg (by norm_num : (0:ℝ)≤1/25)] using sq_lt_sq.mp sq
  have A := candidate_opt_interval
  change (542998588:ℝ)/1000000000≤optimalA ∧ optimalA≤542998590/1000000000 at A
  have ha : 1/2≤a := by linarith only [(abs_lt.mp aclose).1,A.1]
  have ha' : a≤3/5 := by linarith only [(abs_lt.mp aclose).2,A.2]
  have a0 : 0<a := by linarith
  have b0 : 0≤b := mu_nonneg Y
  have P0 : 0≤p := (cap_bounds X 1 zero_le_one).1
  have PA : p≤a := (cap_bounds X 1 zero_le_one).2.1
  have Z0 : 0≤z := (cap_bounds Z a a0.le).1
  have ZA : z≤a := (cap_bounds Z a a0.le).2.2
  have YA : y≤a := (cap_bounds Y a a0.le).2.2
  have W := (sharp_cap_coordinates X Z a0 hab hb).1
  have D := (sharp_cap_coordinates X Z a0 hab hb).2
  have Err : 9*(p+(a-y)+(a-z))≤9*stabilityScore X Y Z := by
    unfold stabilityScore
    dsimp only
    nlinarith only [W,D,sq_nonneg (a-optimalA)]
  let l:=1+a-max p z
  let h:=1+a-min p z
  have L1 : |l-1|≤a-z := by
    dsimp [l]
    have H : 0≤1+a-max p z-1 := by linarith only [max_le PA ZA]
    rw [abs_of_nonneg H]
    linarith only [le_max_right p z]
  have H1 : |h-(1+a)|≤p := by
    dsimp [h]
    have H : 1+a-min p z-(1+a)≤0 := by linarith only [le_min P0 Z0]
    rw [abs_of_nonpos H]
    linarith only [min_le_left p z]
  have J := shoulder_tent_lip Y l h 1 (1+a)
  have J' : r₂-tentMean Y 1 (1+a)/a ≤8*(p+(a-z)) := by
    dsimp [r₂,sharpRowTent,l,h] at J ⊢
    rw [←sub_div]
    apply (div_le_iff₀ a0).2
    have N := mul_nonneg (show 0≤8*a-4 by linarith) (show 0≤p+(a-z) by linarith)
    have H := add_le_add L1 H1
    dsimp [l,h] at H
    nlinarith only [J,H,N]
  have LE : (u-y)-(1-a)*r₂ = L-E := by dsimp [L,E]; ring
  have R : (u-y)/(1-a)-r₂≤(5/2)*L := by
    have d : 0<1-a := by linarith
    have H : (u-y)/(1-a)-r₂ = (L-E)/(1-a) := by
      rw [←LE]
      field_simp [d.ne']
    rw [H]
    apply (div_le_iff₀ d).2
    have N := mul_nonneg (show 0≤(5/2)*(1-a)-1 by linarith) L0
    nlinarith only [N,E0]
  have Mbound : |(1+(a-(p+z)/2))-c|≤(p+(a-z))/2 := by
    dsimp [c]
    apply abs_le.mpr
    constructor <;> linarith only [P0,ZA]
  have H := shoulder_stop_lip Y c (1+(a-(p+z)/2))
  rw [abs_sub_comm] at H
  have H2e : sharpRowStop Y 1 a p z=P₂+(1+a/2-p/2) := by dsimp [P₂]; ring
  change stop Y c≤sharpRowStop Y 1 a p z+|(1+(a-(p+z)/2))-c| at H
  rw [H2e] at H
  have Tail : stop Y c-c≤P₂+(a-z)/2 := by dsimp [c] at *; linarith only [H,Mbound]
  have Q := shoulder_middle_distance_panel Y ha ha'
  dsimp only at Q
  change (∑ i,Y.p i*min |Y.x i-a| |Y.x i-c|)≤a-y+(stop Y c-c)+(u-y)/(1-a)-tentMean Y 1 (1+a)/a at Q
  have Q' : (∑ i,Y.p i*min |Y.x i-a| |Y.x i-c|)≤9*(p+(a-y)+(a-z))+3*(L+P₂) := by
    linarith only [Q,R,J',Tail,L0,P20,P0,YA,ZA]
  have Q'' : (∑ i,Y.p i*min |Y.x i-a| |Y.x i-c|)≤9*stabilityScore X Y Z+3*(L+E+P₁+P₂+P₃+U) := by
    linarith only [Q',Err,E0,P10,P30,U0]
  have G' : stabilityScore X Y Z≤(2:ℝ)^40*(-g) := by
    norm_num at G ⊢
    linarith only [G]
  change (∑ i,Y.p i*min |Y.x i-a| |Y.x i-c|)≤(789*(2:ℝ)^40+180)*(-g)
  calc
    _ ≤ 9*stabilityScore X Y Z+3*(L+E+P₁+P₂+P₃+U) := Q''
    _ ≤ 9*(2:ℝ)^40*(-g)+3*(20*(13*(2:ℝ)^40+3)*(-g)) := by linarith only [G',S]
    _ = _ := by ring

#print axioms shoulder_tent_lip
#print axioms shoulder_middle_distance_panel
#print axioms shoulder_middle_distance
end
end SharpIntervals
