import MathProofs.SequentialDyadicCachedAxes
import MathProofs.SequentialGaussianWeightEndpoints

/-! At zero true strength, a stable monotone rational form avoids
repeated exponentials, excess dependencies and variable-size fractions. -/
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

noncomputable def zeroRiskRatio (r k : ℝ) : ℝ :=
  (1-r^2)/(1+r^2+2*k*r)

theorem zeroRiskRatio_den_pos {r k : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k) :
    0 < 1+r^2+2*k*r := by positivity

theorem zeroRiskRatio_mono {r s k l : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1)
    (hk : 0 ≤ k) (hkl : k ≤ l) : zeroRiskRatio s l ≤ zeroRiskRatio r k := by
  have hs₀ := hr.trans hrs
  have hl := hk.trans hkl
  have hpow := pow_le_pow_left₀ hr hrs 2
  have hnum : 0 ≤ 1-r^2 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hr (hrs.trans hs) 2)
  have hden : 1+r^2+2*k*r ≤ 1+s^2+2*l*s := by
    have h := mul_le_mul hkl hrs hr hl
    linarith
  unfold zeroRiskRatio
  exact div_le_div_of_nonneg_right (sub_le_sub_left hpow _) (zeroRiskRatio_den_pos hs₀ hl).le
    |>.trans (div_le_div_of_nonneg_left hnum (zeroRiskRatio_den_pos hr hk) hden)

theorem zeroRiskRatio_nonneg {r k : ℝ} (hr : r ∈ Icc 0 1) (hk : 0 ≤ k) :
    0 ≤ zeroRiskRatio r k :=
  div_nonneg (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hr.1 hr.2 2))
    (zeroRiskRatio_den_pos hr.1 hk).le

theorem saddleForecast_eq_exp_ratio (b w u z : ℝ) (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    2 * saddleForecast b w (u^2) z =
      zeroRiskRatio (Real.exp (-(b*u*z))) ((1-w)/w*Real.exp (b^2*u^2/2)) := by
  let x := b*u*z
  let k := (1-w)/w*Real.exp (b^2*u^2/2)
  let r := Real.exp (-x)
  have hk : 0 ≤ k := mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
  have hr : 0 < r := Real.exp_pos _
  have hp : 0 < Real.cosh x + k := add_pos_of_pos_of_nonneg (Real.cosh_pos _) hk
  have hE : Real.exp x * r = 1 := by
    rw [show r = Real.exp (-x) from rfl,←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hd : 0 < 1+r^2+2*k*r := zeroRiskRatio_den_pos hr.le hk
  unfold saddleForecast
  rw [Real.sqrt_sq hu]
  change 2*(Real.sinh x/(2*(Real.cosh x+k))) = zeroRiskRatio r k
  rw [show 2*(Real.sinh x/(2*(Real.cosh x+k))) = Real.sinh x/(Real.cosh x+k) by
    field_simp [hp.ne']; ring]
  unfold zeroRiskRatio
  apply (div_eq_div_iff hp.ne' hd.ne').mpr
  have hS : 2*r*Real.sinh x = 1-r^2 := by
    rw [Real.sinh_eq]
    change 2*r*((Real.exp x-r)/2) = _
    nlinarith [hE]
  have hC : 2*r*(Real.cosh x+k) = 1+r^2+2*k*r := by
    rw [Real.cosh_eq]
    change 2*r*((Real.exp x+r)/2+k) = _
    nlinarith [hE]
  rw [←hS,←hC]
  ring

theorem realAppendixKernel_zero_ratio {b w u z : ℝ} (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    realAppendixKernel 0 0 b w u z =
      u*phi z*zeroRiskRatio (Real.exp (-(b*u*z))) ((1-w)/w*Real.exp (b^2*u^2/2))^2 := by
  have h := saddleForecast_eq_exp_ratio b w u z hu hw
  rw [←h]
  norm_num [realAppendixKernel,positiveLossJet,lossJet₀,observationJet₀,shiftedPhi,oracleJet₀]
  ring

namespace DyadicBox
def clampExp (R : DyadicBox) : DyadicBox := ⟨max 0 R.lo,min scale R.hi⟩
def clampNonneg (K : DyadicBox) : DyadicBox := ⟨max 0 K.lo,K.hi⟩

theorem holds_clampExp {R : DyadicBox} {r : ℝ} (h : R.Holds r) (hr : r ∈ Icc 0 1) :
    R.clampExp.Holds r := by
  have a := (div_le_iff₀ scaleR_pos).mp h.1
  have b := (le_div_iff₀ scaleR_pos).mp h.2
  apply holds_of_scaled_bounds
  · change ((max 0 R.lo : ℤ):ℝ) ≤ _
    rw [Int.cast_max,Int.cast_zero,max_le_iff]
    exact ⟨mul_nonneg hr.1 scaleR_pos.le,a⟩
  · change _ ≤ ((min scale R.hi : ℤ):ℝ)
    rw [Int.cast_min,le_min_iff]
    exact ⟨by simpa using (mul_le_mul_of_nonneg_right hr.2 scaleR_pos.le),b⟩

theorem holds_clampNonneg {K : DyadicBox} {k : ℝ} (h : K.Holds k) (hk : 0 ≤ k) :
    K.clampNonneg.Holds k := by
  refine ⟨(div_le_iff₀ scaleR_pos).mpr ?_,h.2⟩
  change ((max 0 K.lo : ℤ):ℝ) ≤ _
  rw [Int.cast_max,Int.cast_zero,max_le_iff]
  exact ⟨mul_nonneg hk scaleR_pos.le,(div_le_iff₀ scaleR_pos).mp h.1⟩

def zeroRatioSqFloor (r k : ℤ) : ℤ :=
  let R := r*r
  let T := scale*scale
  let N := T-R
  let D := T+R+2*k*r
  N*N*scale/(D*D)

def zeroRatioSqCeil (r k : ℤ) : ℤ :=
  let R := r*r
  let T := scale*scale
  let N := T-R
  let D := T+R+2*k*r
  ceilQuot (N*N*scale) (D*D)

def zeroRatioSqBox (R K : DyadicBox) : DyadicBox :=
  let X := R.clampExp
  let Y := K.clampNonneg
  ⟨zeroRatioSqFloor X.hi Y.hi, zeroRatioSqCeil X.lo Y.lo⟩

private theorem zeroRatioSq_rational (r k : ℤ) :
    zeroRiskRatio ((r:ℝ)/(scale:ℝ)) ((k:ℝ)/(scale:ℝ))^2 =
    (((scale:ℝ)*(scale:ℝ)-(r:ℝ)*(r:ℝ))^2)/
      (((scale:ℝ)*(scale:ℝ)+(r:ℝ)*(r:ℝ)+2*(k:ℝ)*(r:ℝ))^2) := by
  have hS := scaleR_pos.ne'
  have hT : (scale:ℝ)*(scale:ℝ) ≠ 0 := mul_ne_zero hS hS
  have h₁ : 1 - ((r:ℝ)/(scale:ℝ))^2 =
      ((scale:ℝ)*(scale:ℝ)-(r:ℝ)*(r:ℝ))/((scale:ℝ)*(scale:ℝ)) := by field_simp [hS]; ring
  have h₂ : 1 + ((r:ℝ)/(scale:ℝ))^2 + 2*((k:ℝ)/(scale:ℝ))*((r:ℝ)/(scale:ℝ)) =
      ((scale:ℝ)*(scale:ℝ)+(r:ℝ)*(r:ℝ)+2*(k:ℝ)*(r:ℝ))/((scale:ℝ)*(scale:ℝ)) := by
    field_simp [hS]
    ring
  unfold zeroRiskRatio
  rw [h₁,h₂,div_div_div_cancel_right₀ hT,div_pow]

theorem zeroRatioSqBox_sound {R K : DyadicBox} {r k : ℝ}
    (hR : R.Holds r) (hK : K.Holds k) (hr : r ∈ Icc 0 1) (hk : 0 ≤ k) :
    (zeroRatioSqBox R K).Holds ((zeroRiskRatio r k)^2) := by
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
  refine ⟨le_trans ?_ (pow_le_pow_left₀ (zeroRiskRatio_nonneg ⟨hr.1.trans hx.2,hU⟩ (hk.trans hy.2)) h₁ 2),
    (pow_le_pow_left₀ (zeroRiskRatio_nonneg hr hk) h₂ 2).trans ?_⟩
  · let t := scale*scale
    let d := t+X.hi*X.hi+2*Y.hi*X.hi
    let n := t-X.hi*X.hi
    have hrI : 0 ≤ X.hi := by
      have h := (le_div_iff₀ scaleR_pos).mp hx.2
      exact_mod_cast (mul_nonneg hr.1 scaleR_pos.le).trans h
    have hkI : 0 ≤ Y.hi := by
      have h := (le_div_iff₀ scaleR_pos).mp hy.2
      exact_mod_cast (mul_nonneg hk scaleR_pos.le).trans h
    have hd : 0 < d*d := by
      have hd₀ : 0 < d := by
        dsimp [d,t]
        exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos scale_pos scale_pos)
          (mul_nonneg hrI hrI)) (mul_nonneg (mul_nonneg (by decide) hkI) hrI)
      positivity
    rw [show zeroRiskRatio X.upper Y.upper ^ 2 = ((n*n:ℤ):ℝ)/((d*d:ℤ):ℝ) by
      rw [upper,upper,zeroRatioSq_rational]; push_cast [t,d,n]; ring]
    apply (div_le_iff₀ scaleR_pos).mpr
    have hh := cast_floor_le (n*n*scale) (d*d) hd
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
    have hd : 0 < d*d := mul_pos hd₀ hd₀
    rw [show zeroRiskRatio X.lower Y.lower ^ 2 = ((n*n:ℤ):ℝ)/((d*d:ℤ):ℝ) by
      rw [lower,lower,zeroRatioSq_rational]; push_cast [t,d,n]; ring]
    apply (le_div_iff₀ scaleR_pos).mpr
    have hh := le_cast_ceil (n*n*scale) (d*d) hd
    convert hh using 1 <;> push_cast <;> ring
end DyadicBox

#print axioms saddleForecast_eq_exp_ratio
#print axioms zeroRatioSqBox_sound
end MathProofs.SequentialRobustLearning
