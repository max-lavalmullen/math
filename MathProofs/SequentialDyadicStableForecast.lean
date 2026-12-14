import MathProofs.SequentialDyadicZeroRisk

/-! Outward rational enclosure of the monotone unsquared forecast ratio. -/
open Set
namespace MathProofs.SequentialRobustLearning.DyadicBox
set_option maxHeartbeats 750000

def zeroRatioFloor (r k : ℤ) : ℤ :=
  let R := r*r
  let T := scale*scale
  let N := T-R
  let D := T+R+2*k*r
  N*scale/D

def zeroRatioCeil (r k : ℤ) : ℤ :=
  let R := r*r
  let T := scale*scale
  let N := T-R
  let D := T+R+2*k*r
  ceilQuot (N*scale) D

def zeroRatioBox (R K : DyadicBox) : DyadicBox :=
  let X := R.clampExp
  let Y := K.clampNonneg
  ⟨zeroRatioFloor X.hi Y.hi, zeroRatioCeil X.lo Y.lo⟩

private theorem zeroRatio_rational (r k : ℤ) :
    zeroRiskRatio ((r:ℝ)/(scale:ℝ)) ((k:ℝ)/(scale:ℝ)) =
    ((scale:ℝ)*(scale:ℝ)-(r:ℝ)*(r:ℝ))/
      ((scale:ℝ)*(scale:ℝ)+(r:ℝ)*(r:ℝ)+2*(k:ℝ)*(r:ℝ)) := by
  have hS := scaleR_pos.ne'
  have hT : (scale:ℝ)*(scale:ℝ) ≠ 0 := mul_ne_zero hS hS
  have h₁ : 1 - ((r:ℝ)/(scale:ℝ))^2 =
      ((scale:ℝ)*(scale:ℝ)-(r:ℝ)*(r:ℝ))/((scale:ℝ)*(scale:ℝ)) := by field_simp [hS]; ring
  have h₂ : 1 + ((r:ℝ)/(scale:ℝ))^2 + 2*((k:ℝ)/(scale:ℝ))*((r:ℝ)/(scale:ℝ)) =
      ((scale:ℝ)*(scale:ℝ)+(r:ℝ)*(r:ℝ)+2*(k:ℝ)*(r:ℝ))/((scale:ℝ)*(scale:ℝ)) := by
    field_simp [hS]
    ring
  unfold zeroRiskRatio
  rw [h₁,h₂,div_div_div_cancel_right₀ hT]

theorem zeroRatioBox_sound {R K : DyadicBox} {r k : ℝ}
    (hR : R.Holds r) (hK : K.Holds k) (hr : r ∈ Icc 0 1) (hk : 0 ≤ k) :
    (zeroRatioBox R K).Holds (zeroRiskRatio r k) := by
  let X := R.clampExp
  let Y := K.clampNonneg
  have hx := holds_clampExp hR hr
  have hy := holds_clampNonneg hK hk
  have hL : 0 ≤ X.lower := div_nonneg (by
    change 0 ≤ ((max 0 R.lo : ℤ):ℝ)
    exact_mod_cast le_max_left (0:ℤ) R.lo) scaleR_pos.le
  have hY : 0 ≤ Y.lower := div_nonneg (by
    change 0 ≤ ((max 0 K.lo : ℤ):ℝ)
    exact_mod_cast le_max_left (0:ℤ) K.lo) scaleR_pos.le
  have hU : X.upper ≤ 1 := (div_le_iff₀ scaleR_pos).mpr (by
    change ((min scale R.hi : ℤ):ℝ) ≤ 1*(scale:ℝ)
    rw [one_mul]
    exact_mod_cast min_le_left scale R.hi)
  have h₁ := zeroRiskRatio_mono hr.1 hx.2 hU hk hy.2
  have h₂ := zeroRiskRatio_mono hL hx.1 hr.2 hY hy.1
  refine ⟨le_trans ?_ h₁,h₂.trans ?_⟩
  · let t := scale*scale
    let d := t+X.hi*X.hi+2*Y.hi*X.hi
    let n := t-X.hi*X.hi
    have hrI : 0 ≤ X.hi := by
      have h := (le_div_iff₀ scaleR_pos).mp hx.2
      exact_mod_cast (mul_nonneg hr.1 scaleR_pos.le).trans h
    have hkI : 0 ≤ Y.hi := by
      have h := (le_div_iff₀ scaleR_pos).mp hy.2
      exact_mod_cast (mul_nonneg hk scaleR_pos.le).trans h
    have hd : 0 < d := by
      dsimp [d,t]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos scale_pos scale_pos)
        (mul_nonneg hrI hrI)) (mul_nonneg (mul_nonneg (by decide) hkI) hrI)
    rw [show zeroRiskRatio X.upper Y.upper = (n:ℝ)/(d:ℝ) by
      rw [upper,upper,zeroRatio_rational]; push_cast [t,d,n]; ring]
    apply (div_le_iff₀ scaleR_pos).mpr
    have hh := cast_floor_le (n*scale) d hd
    change _ ≤ _ at hh
    convert hh using 1 <;> push_cast <;> ring
  · let t := scale*scale
    let d := t+X.lo*X.lo+2*Y.lo*X.lo
    let n := t-X.lo*X.lo
    have hrI : 0 ≤ X.lo := le_max_left _ _
    have hkI : 0 ≤ Y.lo := le_max_left _ _
    have hd₀ : 0 < d := by
      dsimp [d,t]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos scale_pos scale_pos)
        (mul_nonneg hrI hrI)) (mul_nonneg (mul_nonneg (by decide) hkI) hrI)
    rw [show zeroRiskRatio X.lower Y.lower = (n:ℝ)/(d:ℝ) by
      rw [lower,lower,zeroRatio_rational]; push_cast [t,d,n]; ring]
    apply (le_div_iff₀ scaleR_pos).mpr
    have hh := le_cast_ceil (n*scale) d hd₀
    convert hh using 1 <;> push_cast <;> ring

#print axioms zeroRatioBox_sound
end MathProofs.SequentialRobustLearning.DyadicBox
