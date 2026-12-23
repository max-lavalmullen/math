import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic
namespace OrderValue

/-- Use either the baseline slack at the far endpoint or the extra
    negative slope starting at the near endpoint. -/
theorem quantitative_margin {F F0 p lo hi slope rate : ℝ}
    (hlo : lo ≤ p) (hhi : p ≤ hi) (hr : 0 ≤ rate)
    (hF : F ≤ F0 + slope * (p-lo)) (hs : slope ≤ 0)
    (cert : F0 + rate*hi ≤ 0 ∨ (F0 + rate*lo ≤ 0 ∧ slope ≤ -rate)) :
    F ≤ -rate*p := by
  rcases cert with h | ⟨h, q⟩
  · have A := mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hlo)
    have B := mul_le_mul_of_nonneg_left hhi hr
    linarith only [hF,h,A,B]
  · have Q := mul_le_mul_of_nonneg_right q (sub_nonneg.mpr hlo)
    calc
      F ≤ F0 + slope * (p-lo) := hF
      _ ≤ F0 + (-rate) * (p-lo) := add_le_add_left Q _
      _ = (F0+rate*lo)-rate*p := by ring
      _ ≤ -rate*p := by linarith only [h]

/-- Endpoint checks imply the correction throughout the whole interval. -/
theorem quantitative_margin_endpoints {F F0 p lo hi slope rate : ℝ}
    (hlo : lo ≤ p) (hhi : p ≤ hi)
    (hF : F ≤ F0 + slope * (p-lo))
    (hL : F0 + rate*lo ≤ 0)
    (hU : F0 + slope*(hi-lo) + rate*hi ≤ 0) :
    F ≤ -rate*p := by
  by_cases s : 0 ≤ slope+rate
  · have h := mul_le_mul_of_nonneg_left (sub_le_sub_right hhi lo) s
    have h1 : F0 + slope*(p-lo)+rate*p ≤ F0 + slope*(hi-lo)+rate*hi := by
      calc
        _ = F0 + rate*lo + (slope+rate)*(p-lo) := by ring
        _ ≤ F0 + rate*lo + (slope+rate)*(hi-lo) := add_le_add_left h _
        _ = _ := by ring
    linarith only [hF,h1,hU]
  · have h := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge s) (sub_nonneg.mpr hlo)
    have h1 : F0 + slope*(p-lo)+rate*p ≤ F0+rate*lo := by
      rw [show F0 + slope*(p-lo)+rate*p = F0 + rate*lo + (slope+rate)*(p-lo) by ring]
      linarith only [h]
    linarith only [hF,h1,hL]

theorem additive_retention_of_margin {H R k p rate : ℝ} (hk : 0 ≤ k)
    (h : 12*(R-H)-3*k*H ≤ -rate*p) :
    4/(4+k)*R + rate*p/(12+3*k) ≤ H := by
  have D : 0 < 12+3*k := by linarith only [hk]
  have C : 0 < 4+k := by linarith only [hk]
  have I : (4/(4+k):ℝ) = 12/(12+3*k) := by
    apply (div_eq_div_iff (ne_of_gt C) (ne_of_gt D)).2
    ring
  rw [I, div_mul_eq_mul_div, ← add_div]
  apply (div_le_iff₀ D).2
  linarith only [h, show H*(12+3*k)=12*H+3*k*H by ring]

noncomputable def targetK : ℝ := (200-16*Real.sqrt 102)/217

theorem targetK_gt_rational_gap :
    (1769950275:ℝ)/10^10 + (1:ℝ)/2^40 < targetK := by
  let q : ℝ := (200-217*((1769950275:ℝ)/10^10+(1:ℝ)/2^40))/16
  have hq : 0 < q := by norm_num [q]
  have hs : Real.sqrt 102 < q := (Real.sqrt_lt' hq).2 (by norm_num [q])
  unfold targetK
  dsimp [q] at hs
  linarith only [hs]

theorem numerical_quantitative_margin {H J p : ℝ}
    (hH : 1 ≤ 3*H) (hp : p ≤ 1)
    (cert : J-3*((1769950275:ℝ)/10^10)*H ≤ 0) :
    J-3*targetK*H ≤ -((1:ℝ)/2^40)*p := by
  have hA : (1:ℝ)/2^40 ≤ targetK-(1769950275:ℝ)/10^10 := by
    linarith only [targetK_gt_rational_gap]
  have hB := mul_le_mul_of_nonneg_right hA (show 0≤3*H by linarith only [hH])
  have hC := mul_le_mul_of_nonneg_left hH (show (0:ℝ)≤1/2^40 by norm_num)
  have hD := mul_le_mul_of_nonneg_left hp (show (0:ℝ)≤1/2^40 by norm_num)
  linarith only [cert,hB,hC,hD,show (targetK-(1769950275:ℝ)/10^10)*(3*H)=
    3*targetK*H-3*((1769950275:ℝ)/10^10)*H by ring]

#print axioms targetK_gt_rational_gap
#print axioms numerical_quantitative_margin
#print axioms quantitative_margin
#print axioms quantitative_margin_endpoints
#print axioms additive_retention_of_margin
end OrderValue
