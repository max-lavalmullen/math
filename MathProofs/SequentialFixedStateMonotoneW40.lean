import MathProofs.SequentialFixedStateCurvatureShiftW39
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1800000

/-- Forecast derivative weight, using the one independent positive exponential. -/
def fixedNormWeightW40 (k v : ℝ) : ℝ :=
  (v*(k*v+2)*(k*v^2+k+4*v))/(k*v+v^2+1)^3

def fixedNormPrimeNumeratorW40 (k v : ℝ) : ℝ :=
  (((((-2*k^2*v+(k^3-18*k))*v-32)*v-k^3)*v+(16-2*k^2))*v+2*k)

theorem fixedNorm_den_pos_w40 {k v : ℝ} (hk : 0 ≤ k) (hv : 0 ≤ v) :
    0 < k*v+v^2+1 := by positivity

theorem fixedNorm_weight_eq_w40 (b w u z : ℝ) (hw : w ∈ Ioo 0 1) :
    let k := 2*((1-w)/w)*Real.exp (b^2*u^2/2)
    let v := Real.exp (b*u*z)
    fixedStateWeight b w u z = b*u^3*fixedNormWeightW40 k v := by
  let k := 2*((1-w)/w)*Real.exp (b^2*u^2/2)
  let v := Real.exp (b*u*z)
  change fixedStateWeight b w u z = b*u^3*fixedNormWeightW40 k v
  have hv : 0 < v := Real.exp_pos _
  have hk : 0 ≤ k := mul_nonneg
    (mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le)) (Real.exp_nonneg _)
  have hP := fixedStateWeight_exp b w u z hw
  change b*u^3*(2*Real.exp (-(b*u*z))+k)*
    (4+k*(v+Real.exp (-(b*u*z))))/(v+Real.exp (-(b*u*z))+k)^3 = _ at hP
  rw [←hP,Real.exp_neg]
  change b*u^3*(2*v⁻¹+k)*(4+k*(v+v⁻¹))/(v+v⁻¹+k)^3 = _
  have hD : v+v⁻¹+k = (k*v+v^2+1)/v := by
    field_simp [hv.ne']
    ring
  rw [hD]
  unfold fixedNormWeightW40
  field_simp [hv.ne',(fixedNorm_den_pos_w40 hk hv.le).ne']
  <;> ring

theorem fixedNorm_weight_deriv_w40 {k v : ℝ} (hk : 0 ≤ k) (hv : 0 ≤ v) :
    HasDerivAt (fixedNormWeightW40 k)
      (fixedNormPrimeNumeratorW40 k v/(k*v+v^2+1)^4) v := by
  have hv0 : k*v+v^2+1 ≠ 0 := (fixedNorm_den_pos_w40 hk hv).ne'
  have hI := hasDerivAt_id v
  have hA := (hI.const_mul k).add_const 2
  have hB := (((hI.pow 2).const_mul k).add_const k).add (hI.const_mul 4)
  have hD := ((hI.const_mul k).add (hI.pow 2)).add_const 1
  have H := ((hI.mul hA).mul hB).div (hD.pow 3) (pow_ne_zero _ hv0)
  convert H using 1
  simp [fixedNormPrimeNumeratorW40]
  field_simp [hv0]
  ring

theorem fixedNorm_monotone_w40 {k l r : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l)
    (h : ∀ v ∈ Icc l r, 0 ≤ fixedNormPrimeNumeratorW40 k v) :
    MonotoneOn (fixedNormWeightW40 k) (Icc l r) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc l r)
  · intro v hv
    exact (fixedNorm_weight_deriv_w40 hk (hl.trans hv.1)).continuousAt.continuousWithinAt
  · intro v hv
    have hv' := interior_subset hv
    exact (fixedNorm_weight_deriv_w40 hk (hl.trans hv'.1)).differentiableAt.differentiableWithinAt
  · intro v hv
    have hv' := interior_subset hv
    rw [(fixedNorm_weight_deriv_w40 hk (hl.trans hv'.1)).deriv]
    exact div_nonneg (h v hv') (pow_nonneg (fixedNorm_den_pos_w40 hk (hl.trans hv'.1)).le _)

theorem fixedNorm_antitone_w40 {k l r : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l)
    (h : ∀ v ∈ Icc l r, fixedNormPrimeNumeratorW40 k v ≤ 0) :
    AntitoneOn (fixedNormWeightW40 k) (Icc l r) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc l r)
  · intro v hv
    exact (fixedNorm_weight_deriv_w40 hk (hl.trans hv.1)).continuousAt.continuousWithinAt
  · intro v hv
    have hv' := interior_subset hv
    exact (fixedNorm_weight_deriv_w40 hk (hl.trans hv'.1)).differentiableAt.differentiableWithinAt
  · intro v hv
    have hv' := interior_subset hv
    rw [(fixedNorm_weight_deriv_w40 hk (hl.trans hv'.1)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (h v hv') (pow_nonneg (fixedNorm_den_pos_w40 hk (hl.trans hv'.1)).le _)

#print axioms fixedNorm_weight_eq_w40
#print axioms fixedNorm_weight_deriv_w40
#print axioms fixedNorm_monotone_w40
#print axioms fixedNorm_antitone_w40
end
end MathProofs.SequentialRobustLearning
