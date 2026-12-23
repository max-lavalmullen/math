import MathProofs.OrderValueOffBalance
namespace OrderValue
noncomputable section

def peakW (a q b f : ℝ) := max b ((1-q)*a+q+f)
def peakH (a q b f : ℝ) :=
  (1+a+f/2)+(1+a/2+max 0 (f-q*a/2))+max 1 ((a+b+peakW a q b f)/2)
def peakD (a q b f : ℝ) :=
  max 0 (min f (q*a-f)) + min (max 0 (a+b-1)) (max 0 (1-peakW a q b f))

/-- Above the midpoint, clipping the upper shoulder atom (holding its mean fixed)
    weakly increases the loss numerator and weakly decreases the hidden value. -/
theorem shoulder_clip_above_midpoint {a q b f : ℝ}
    (ha : 0≤a) (hq : 0≤q) (hh : q*a/2≤f) :
    let m := q*a/2
    peakH a q b m ≤ peakH a q b f ∧
    peakD a q b f ≤ peakD a q b m := by
  dsimp only
  have m0 : 0≤q*a/2 := div_nonneg (mul_nonneg hq ha) (by norm_num)
  have w := max_le_max_left b (add_le_add_left hh ((1-q)*a+q))
  change peakW a q b (q*a/2) ≤ peakW a q b f at w
  constructor
  · unfold peakH
    have v := max_le_max_left 1
      (show (a+b+peakW a q b (q*a/2))/2≤(a+b+peakW a q b f)/2 by linarith only [w])
    have c := max_le_max_left 0
      (show q*a/2-q*a/2≤f-q*a/2 by linarith only [hh])
    linarith only [c,v,hh]
  · unfold peakD
    have yd : max 0 (min f (q*a-f)) ≤ max 0 (min (q*a/2) (q*a-q*a/2)) := by
      apply max_le_max_left
      exact le_min ((min_le_right _ _).trans (by linarith only [hh]))
        ((min_le_right _ _).trans (by linarith only [hh]))
    have zd := min_le_min_left (max 0 (a+b-1)) (max_le_max_left 0 (sub_le_sub_left w 1))
    exact add_le_add yd zd

theorem shoulder_clip_feasible {a q b f : ℝ} (ha : 0≤a) (hq : 0≤q) (hq1 : q≤1)
    (hh : q*a/2≤f) (c0 : 0≤b-q-f) (b1 : b≤1) :
    0≤b-q-q*a/2 ∧ b-q-q*a/2≤1-q := by
  have m0 : 0≤q*a/2 := div_nonneg (mul_nonneg hq ha) (by norm_num)
  constructor <;> linarith only [c0,b1,m0,hh]

/-- This cross-multiplied comparison avoids zero-division cases in the fraction. -/
theorem shoulder_clip_improves_ratio {a q b f : ℝ} (ha : 0≤a) (hq : 0≤q)
    (hh : q*a/2≤f) :
    peakD a q b f * peakH a q b (q*a/2) ≤ peakD a q b (q*a/2) * peakH a q b f := by
  obtain ⟨H,D⟩ := shoulder_clip_above_midpoint (b:=b) ha hq hh
  have d0 : 0≤peakD a q b (q*a/2) := by
    unfold peakD
    exact add_nonneg (le_max_left _ _) (le_min (le_max_left _ _) (le_max_left _ _))
  have m0 : 0≤q*a/2 := div_nonneg (mul_nonneg hq ha) (by norm_num)
  have h0 : 0≤peakH a q b (q*a/2) := by
    unfold peakH
    nlinarith only [ha,m0,le_max_left (0:ℝ) (q*a/2-q*a/2),
      le_max_left (1:ℝ) ((a+b+peakW a q b (q*a/2))/2)]
  exact mul_le_mul D H h0 d0

#print axioms shoulder_clip_above_midpoint
#print axioms shoulder_clip_feasible
#print axioms shoulder_clip_improves_ratio
end
end OrderValue
