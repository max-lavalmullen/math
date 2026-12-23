import MathProofs.OrderValueSharpGlobal.Core.FlexibleCenteredConsequences
import MathProofs.OrderValueScale

namespace SharpIntervals
open OrderValue OrderValueDyadic
noncomputable section

/-- Homogeneous stability score for sorted offers of positive largest mean. -/
def scaledStabilityScore_flexible {n m l : ℕ} (X : Law n) (Y : Law m) (Z : Law l) : ℝ :=
  let a := mu X
  let b := mu Y
  let c := mu Z
  (cap X c + (cap X b-(b/c)*cap X c)+(a-cap Y a)+(a-cap Z a)+
    (b-cap Z b-(b/a)*(a-cap Z a)))+c*(a/c-optimalA)^2

private theorem cap_scale_aux {n : ℕ} (X : Law n) (s t : ℝ) (hs : 0≤s) :
    cap (scaleLaw s hs X) (s*t) = s*cap X t := by
  simp only [cap,mu_scale,stop_scale]
  ring

theorem stabilityScore_scale_inv_flexible {n m l : ℕ} (X : Law n) (Y : Law m) (Z : Law l)
    (hc : 0 < mu Z) :
    let s := (mu Z)⁻¹
    let hs := (inv_pos.mpr hc).le
    stabilityScore (scaleLaw s hs X) (scaleLaw s hs Y) (scaleLaw s hs Z) =
      s*scaledStabilityScore_flexible X Y Z := by
  intro s hs
  have H : s*mu Z=1 := inv_mul_cancel₀ hc.ne'
  have E (t : ℝ) : s*t=t/mu Z := by
    rw [div_eq_mul_inv]
    exact mul_comm _ _
  have C : cap (scaleLaw s hs X) 1 = s*cap X (mu Z) := by
    rw [←H,cap_scale_aux]
  have D : (s*mu Y)/(s*mu X) = mu Y/mu X := by
    rw [mul_div_mul_left _ _ (inv_pos.mpr hc).ne']
  unfold stabilityScore scaledStabilityScore_flexible
  dsimp only
  rw [mu_scale,mu_scale,C]
  simp only [cap_scale_aux]
  rw [D,←E (mu X),←E (mu Y)]
  have J : s*(mu Z*(s*mu X-optimalA)^2) = (s*mu X-optimalA)^2 := by
    rw [←mul_assoc,H,one_mul]
  rw [mul_add,J]
  ring

theorem scaled_stability_of_mixed_cover_flexible {n m l : ℕ} (X : Law n) (Y : Law m) (Z : Law l)
    (hab : mu X≤mu Y) (hbc : mu Y≤mu Z) (hc : 0<mu Z)
    (root : FlexibleCoverBox unit) :
    (4/(4+exactK))*R3 X Y Z +
      ((1:ℝ)/2^40)*scaledStabilityScore_flexible X Y Z/(12+3*exactK) ≤ H3 X Y Z := by
  let s := (mu Z)⁻¹
  have hs : 0<s := inv_pos.mpr hc
  have H : s*mu Z=1 := inv_mul_cancel₀ hc.ne'
  have T := normalized_stability_additive_of_mixed_cover_flexible
    (scaleLaw s hs.le X) (scaleLaw s hs.le Y) (scaleLaw s hs.le Z)
    (by simpa only [mu_scale] using mul_le_mul_of_nonneg_left hab hs.le)
    (by simpa only [mu_scale] using mul_le_mul_of_nonneg_left hbc hs.le)
    (by rw [mu_scale,H]) root
  have E := stabilityScore_scale_inv_flexible X Y Z hc
  dsimp only at E
  rw [r3_scale,h3_scale,E] at T
  apply le_of_mul_le_mul_left _ hs
  linear_combination T

#print axioms stabilityScore_scale_inv_flexible
#print axioms scaled_stability_of_mixed_cover_flexible
end
end SharpIntervals
