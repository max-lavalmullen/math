import MathProofs.SequentialGaussianFactoredGap
import Mathlib.Analysis.Calculus.MeanValue

open Set
namespace MathProofs.SequentialRobustLearning

noncomputable section
set_option maxHeartbeats 800000

/-- A weight quotient with its cancellation exposed; its derivative has no subtractive cancellation. -/
def gapWeightQuotient (c e w : ℝ) : ℝ :=
  ((e/c)*(1-w)^2-w^2)/(w*c+(1-w)*e)^2

theorem gapWeightQuotient_hasDerivAt {c e w : ℝ}
    (hc : 0 < c) (he : 0 < e) (hw : w ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (gapWeightQuotient c e) (-2*e/(w*c+(1-w)*e)^3) w := by
  have hden : 0 < w*c+(1-w)*e := by
    exact add_pos (mul_pos hw.1 hc) (mul_pos (sub_pos.mpr hw.2) he)
  have hi := hasDerivAt_id w
  have hv := (hasDerivAt_const w (1:ℝ)).sub hi
  have hl := (hi.mul_const c).add (hv.mul_const e)
  have hq := ((hv.pow 2).const_mul (e/c)).sub (hi.pow 2)
  have hh := hq.div (hl.pow 2) (pow_ne_zero 2 hden.ne')
  convert hh using 1
  dsimp
  field_simp [hc.ne',hden.ne']
  ring

def gapWeightKernel (b w u z : ℝ) : ℝ :=
  realAppendixKernel 0 b b w u z - realAppendixKernel 0 0 b w u z

theorem gapWeightKernel_eq_quotient {b w u z : ℝ}
    (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    let r := Real.exp (-(b*u*z))
    let e := 2*r*Real.exp (b^2*u^2/2)
    gapWeightKernel b w u z =
      (u*phi z*(1-r^2)^2)*gapWeightQuotient (1+r^2) e w := by
  dsimp only
  rw [gapWeightKernel,gaussian_contactGap_kernel_factored hu hw]
  let r := Real.exp (-(b*u*z))
  let e := Real.exp (b^2*u^2/2)
  have hr : 0 < r := Real.exp_pos _
  have he : 0 < e := Real.exp_pos _
  have hrd : 0 < 1+r^2 := by positivity
  have hD : 0 < 1+r^2+2*((1-w)/w*e)*r := by
    apply zeroRiskRatio_den_pos hr.le
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) he.le
  have hD' : 0 < w*(1+r^2)+(1-w)*(2*r*e) :=
    add_pos (mul_pos hw.1 hrd) (mul_pos (sub_pos.mpr hw.2) (by positivity))
  change u*phi z*(zeroRiskRatio r ((1-w)/w*e))^2*
    (2*((1-w)/w)*((1-w)/w*e)*r/(1+r^2)-1) =
      u*phi z*(1-r^2)^2*gapWeightQuotient (1+r^2) (2*r*e) w
  unfold zeroRiskRatio gapWeightQuotient
  rw [show 1+r^2+2*((1-w)/w*e)*r = (w*(1+r^2)+(1-w)*(2*r*e))/w by
    field_simp [hw.1.ne']
    ring]
  field_simp [hw.1.ne',hrd.ne',hD'.ne']
  ring

def gapWeightJet (b w u z : ℝ) : ℝ :=
  let r := Real.exp (-(b*u*z))
  let e := 2*r*Real.exp (b^2*u^2/2)
  (-(u*phi z*(1-r^2)^2))*(2*e)/(w*(1+r^2)+(1-w)*e)^3

theorem gapWeightKernel_hasDerivAt {b w u z : ℝ}
    (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    HasDerivAt (fun v ↦ gapWeightKernel b v u z) (gapWeightJet b w u z) w := by
  let r := Real.exp (-(b*u*z))
  let e := 2*r*Real.exp (b^2*u^2/2)
  have hr : 0 < r := Real.exp_pos _
  have he : 0 < e := by dsimp [e]; positivity
  have hc : 0 < 1+r^2 := by positivity
  have h := (gapWeightQuotient_hasDerivAt hc he hw).const_mul (u*phi z*(1-r^2)^2)
  have h' : HasDerivAt
      (fun v ↦ (u*phi z*(1-r^2)^2)*gapWeightQuotient (1+r^2) e v)
      (gapWeightJet b w u z) w := by
    convert h using 1
    change -(u*phi z*(1-r^2)^2)*(2*e)/(w*(1+r^2)+(1-w)*e)^3 =
      (u*phi z*(1-r^2)^2)*(-2*e/(w*(1+r^2)+(1-w)*e)^3)
    ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hw] with v hv
  exact gapWeightKernel_eq_quotient hu hv

theorem gapWeightJet_nonpos {b w u z : ℝ}
    (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) : gapWeightJet b w u z ≤ 0 := by
  let r := Real.exp (-(b*u*z))
  let e := 2*r*Real.exp (b^2*u^2/2)
  have he : 0 < e := by dsimp [e]; positivity
  have hd : 0 < w*(1+r^2)+(1-w)*e :=
    add_pos (mul_pos hw.1 (by positivity)) (mul_pos (sub_pos.mpr hw.2) he)
  have hn : 0 ≤ u*phi z*(1-r^2)^2 :=
    mul_nonneg (mul_nonneg hu (phi_pos _).le) (sq_nonneg _)
  change -(u*phi z*(1-r^2)^2)*(2*e)/(w*(1+r^2)+(1-w)*e)^3 ≤ 0
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) (mul_nonneg (by norm_num) he.le)) (pow_nonneg hd.le _)

theorem gapWeightKernel_secant {b l r u z M : ℝ} (hu : 0 ≤ u)
    (hl : l ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioo (0:ℝ) 1) (hlr : l < r)
    (hM : ∀ w ∈ Ioo l r, gapWeightJet b w u z ≤ -M) :
    gapWeightKernel b r u z - gapWeightKernel b l u z ≤ -(r-l)*M := by
  have hD (x : ℝ) (hx : x ∈ Icc l r) :
      HasDerivAt (fun v ↦ gapWeightKernel b v u z) (gapWeightJet b x u z) x :=
    gapWeightKernel_hasDerivAt hu ⟨hl.1.trans_le hx.1,hx.2.trans_lt hr.2⟩
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope (fun v ↦ gapWeightKernel b v u z) hlr
    (fun x hx ↦ (hD x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hD x ⟨hx.1.le,hx.2.le⟩).differentiableAt.differentiableWithinAt)
  rw [(hD x ⟨hx.1.le,hx.2.le⟩).deriv] at he
  have hh := (div_le_iff₀ (sub_pos.mpr hlr)).mp (he ▸ hM x hx)
  linarith only [hh, show -M * (r-l) = -(r-l)*M by ring]

#print axioms gapWeightKernel_secant

#print axioms gapWeightQuotient_hasDerivAt
#print axioms gapWeightKernel_hasDerivAt
#print axioms gapWeightJet_nonpos

end
end MathProofs.SequentialRobustLearning
