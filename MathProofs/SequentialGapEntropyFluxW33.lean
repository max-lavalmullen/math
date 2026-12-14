import MathProofs.SequentialGaussianGapWeightDerivative
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2000000

def gapLikelihood (b u z : ℝ) : ℝ := Real.exp (-(b^2*u^2/2)) * Real.cosh (b*u*z)
def gapLikelihoodOdd (b u z : ℝ) : ℝ := Real.exp (-(b^2*u^2/2)) * Real.sinh (b*u*z)
def gapMix (w x : ℝ) : ℝ := 1-w+w*x
def gapEntropy (w x : ℝ) : ℝ := x * Real.log x + (1-x)*Real.log (gapMix w x)
def gapEntropyD (w x : ℝ) : ℝ := Real.log x + 1 - Real.log (gapMix w x) +
  (1-x)*w/(gapMix w x)
def gapEntropyDD (w x : ℝ) : ℝ := ((1-w)^2/x-w^2)/(gapMix w x)^2

theorem gapLikelihood_pos (b u z : ℝ) : 0 < gapLikelihood b u z :=
  mul_pos (Real.exp_pos _) (Real.cosh_pos _)

theorem gapMix_pos {w x : ℝ} (hw : w ∈ Ioo 0 1) (hx : 0 < x) : 0 < gapMix w x :=
  add_pos (sub_pos.mpr hw.2) (mul_pos hw.1 hx)

theorem gapEntropy_hasDerivAt {w x : ℝ} (hw : w ∈ Ioo 0 1) (hx : 0 < x) :
    HasDerivAt (gapEntropy w) (gapEntropyD w x) x := by
  have hu := hasDerivAt_id x
  have hM : HasDerivAt (gapMix w) w x := by
    change HasDerivAt (fun v : ℝ ↦ (1-w) + w*v) w x
    simpa only [id_eq, mul_one] using (hu.const_mul w).const_add (1-w)
  have hlog := (Real.hasDerivAt_log (gapMix_pos hw hx).ne').comp x hM
  have hh := (hu.mul (Real.hasDerivAt_log hx.ne')).add (((hasDerivAt_const x (1:ℝ)).sub hu).mul hlog)
  convert hh using 1
  dsimp [gapEntropyD]
  field_simp [hx.ne',(gapMix_pos hw hx).ne']
  ring

theorem gapEntropyD_hasDerivAt {w x : ℝ} (hw : w ∈ Ioo 0 1) (hx : 0 < x) :
    HasDerivAt (gapEntropyD w) (gapEntropyDD w x) x := by
  have hu := hasDerivAt_id x
  have hM : HasDerivAt (gapMix w) w x := by
    change HasDerivAt (fun v : ℝ ↦ (1-w) + w*v) w x
    simpa only [id_eq, mul_one] using (hu.const_mul w).const_add (1-w)
  have hp := (gapMix_pos hw hx).ne'
  have hlog := (Real.hasDerivAt_log hp).comp x hM
  have hh := (((Real.hasDerivAt_log hx.ne').add_const 1).sub hlog).add
    ((((hasDerivAt_const x (1:ℝ)).sub hu).mul_const w).div hM hp)
  convert hh using 1
  dsimp [gapEntropyDD]
  field_simp [hx.ne',hp]
  unfold gapMix
  ring

theorem gapLikelihood_time_deriv (b u z : ℝ) :
    HasDerivAt (fun t ↦ gapLikelihood b t z)
      (b*(z*gapLikelihoodOdd b u z-b*u*gapLikelihood b u z)) u := by
  have he := (((hasDerivAt_id u).pow 2).const_mul (b^2)).div_const 2
  have hc := (Real.hasDerivAt_cosh (b*u*z)).comp u (((hasDerivAt_id u).const_mul b).mul_const z)
  convert he.neg.exp.mul hc using 1 <;> simp [gapLikelihood, gapLikelihoodOdd] <;> ring

theorem gapLikelihood_obs_deriv (b u z : ℝ) :
    HasDerivAt (gapLikelihood b u) (b*u*gapLikelihoodOdd b u z) z := by
  have hc := (Real.hasDerivAt_cosh (b*u*z)).comp z ((hasDerivAt_id z).const_mul (b*u))
  convert hc.const_mul (Real.exp (-(b^2*u^2/2))) using 1 <;>
    simp [gapLikelihood,gapLikelihoodOdd] <;> ring

theorem gapLikelihoodOdd_obs_deriv (b u z : ℝ) :
    HasDerivAt (gapLikelihoodOdd b u) (b*u*gapLikelihood b u z) z := by
  have hc := (Real.hasDerivAt_sinh (b*u*z)).comp z ((hasDerivAt_id z).const_mul (b*u))
  convert hc.const_mul (Real.exp (-(b^2*u^2/2))) using 1 <;>
    simp [gapLikelihood,gapLikelihoodOdd] <;> ring

private theorem gapLikelihood_eq_phase (b u z : ℝ) :
    let r := Real.exp (-(b*u*z))
    let e := 2*r*Real.exp (b^2*u^2/2)
    gapLikelihood b u z = (1+r^2)/e ∧ gapLikelihoodOdd b u z = (1-r^2)/e := by
  dsimp only
  let r := Real.exp (-(b*u*z))
  let T := Real.exp (b^2*u^2/2)
  have hR : r ≠ 0 := (Real.exp_pos _).ne'
  have hT : T ≠ 0 := (Real.exp_pos _).ne'
  have h1 : Real.exp (b*u*z) = r⁻¹ := by simp [r,Real.exp_neg]
  have h2 : Real.exp (-(b^2*u^2/2)) = T⁻¹ := by simp [T,Real.exp_neg]
  change gapLikelihood b u z = (1+r^2)/(2*r*T) ∧ gapLikelihoodOdd b u z = (1-r^2)/(2*r*T)
  constructor <;> simp only [gapLikelihood,gapLikelihoodOdd,Real.cosh_eq,Real.sinh_eq,h1,h2] <;>
    change _ = _ <;> field_simp [hR,hT] <;> ring

theorem gapKernel_entropy_form {b w u z : ℝ} (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    gapWeightKernel b w u z =
      u * phi z * gapEntropyDD w (gapLikelihood b u z) * (gapLikelihoodOdd b u z)^2 := by
  let r := Real.exp (-(b*u*z))
  let e := 2*r*Real.exp (b^2*u^2/2)
  have hr : 0 < r := Real.exp_pos _
  have he : 0 < e := mul_pos (mul_pos (by norm_num) hr) (Real.exp_pos _)
  have hc : 0 < 1+r^2 := by positivity
  have hd : 0 < w*(1+r^2)+(1-w)*e :=
    add_pos (mul_pos hw.1 hc) (mul_pos (sub_pos.mpr hw.2) he)
  obtain ⟨hL,hS⟩ := gapLikelihood_eq_phase b u z
  rw [gapWeightKernel_eq_quotient hu hw,hL,hS]
  change (u*phi z*(1-r^2)^2)*gapWeightQuotient (1+r^2) e w =
    u*phi z*gapEntropyDD w ((1+r^2)/e)*((1-r^2)/e)^2
  have hM : gapMix w ((1+r^2)/e) = (w*(1+r^2)+(1-w)*e)/e := by
    unfold gapMix
    field_simp [he.ne']
    ring
  rw [gapEntropyDD,hM,gapWeightQuotient]
  field_simp [he.ne',hc.ne',hd.ne']
  ring

def gapEntropyDensity (b w u z : ℝ) : ℝ := phi z * gapEntropy w (gapLikelihood b u z)
def gapEntropyFlux (b w u z : ℝ) : ℝ := phi z * gapEntropyD w (gapLikelihood b u z) * gapLikelihoodOdd b u z

def gapFluxZ (b w u z : ℝ) : ℝ :=
  (-z*phi z)*gapEntropyD w (gapLikelihood b u z)*gapLikelihoodOdd b u z +
  phi z*gapEntropyDD w (gapLikelihood b u z)*(b*u)*(gapLikelihoodOdd b u z)^2 +
  phi z*gapEntropyD w (gapLikelihood b u z)*(b*u)*gapLikelihood b u z

theorem gapEntropyFlux_obs_deriv {b w u z : ℝ} (hw : w ∈ Ioo 0 1) :
    HasDerivAt (gapEntropyFlux b w u) (gapFluxZ b w u z) z := by
  have hD := (gapEntropyD_hasDerivAt hw (gapLikelihood_pos b u z)).comp z
    (gapLikelihood_obs_deriv b u z)
  have hh := ((hasDerivAt_phi z).mul hD).mul (gapLikelihoodOdd_obs_deriv b u z)
  convert hh using 1
  simp only [gapFluxZ,Function.comp_apply,Pi.mul_apply]
  ring

theorem gapEntropyDensity_time_deriv {b w u z : ℝ} (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    HasDerivAt (fun t ↦ gapEntropyDensity b w t z)
      (b^2*gapWeightKernel b w u z-b*gapFluxZ b w u z) u := by
  have hE := (gapEntropy_hasDerivAt hw (gapLikelihood_pos b u z)).comp u
    (gapLikelihood_time_deriv b u z)
  convert hE.const_mul (phi z) using 1
  rw [gapKernel_entropy_form hu hw]
  unfold gapFluxZ
  ring

#print axioms gapEntropyDensity_time_deriv
#print axioms gapEntropyFlux_obs_deriv
end
end MathProofs.SequentialRobustLearning
