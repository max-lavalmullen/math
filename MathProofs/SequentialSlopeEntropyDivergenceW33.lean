import MathProofs.SequentialSlopeEntropyCoreW33

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2600000

theorem slopeEntropyLogD_hasDerivAt {w x : ℝ} (hw : w ∈ Ioo 0 1) (hx : 0 < x) :
    HasDerivAt (slopeEntropyLogD w) (-1/x^2+w^2/(gapMix w x)^2) x := by
  have hu := hasDerivAt_id x
  have hm : HasDerivAt (gapMix w) w x := by
    change HasDerivAt (fun v : ℝ ↦ (1-w) + w*v) w x
    simpa only [id_eq,mul_one] using (hu.const_mul w).const_add (1-w)
  have hp := (gapMix_pos hw hx).ne'
  have h := ((hasDerivAt_const x (1:ℝ)).div hu hx.ne').sub
    ((hasDerivAt_const x w).div hm hp)
  convert h using 1
  simp
  ring

def slAL (b u z : ℝ) : ℝ := b*(z*gapLikelihoodOdd b u z-b*u*gapLikelihood b u z)
def slAS (b u z : ℝ) : ℝ := b*(z*gapLikelihood b u z-b*u*gapLikelihoodOdd b u z)
def slZL (b u z : ℝ) : ℝ := b*u*gapLikelihoodOdd b u z
def slZS (b u z : ℝ) : ℝ := b*u*gapLikelihood b u z

def slopeLikeA_t (b u z : ℝ) : ℝ :=
  z*gapLikelihoodOdd b u z+u*z*slAS b u z-2*b*u*gapLikelihood b u z-b*u^2*slAL b u z

def slopeLikeT_z (b u z : ℝ) : ℝ :=
  slZS b u z+b*u*(gapLikelihood b u z+z*slZL b u z-b*u*slZS b u z)

theorem slopeLikeA_time_deriv (b u z : ℝ) :
    HasDerivAt (fun t ↦ slopeLikeA b t z) (slopeLikeA_t b u z) u := by
  have hL := gapLikelihood_time_deriv b u z
  have hS := gapLikelihoodOdd_time_deriv b u z
  have hi := hasDerivAt_id u
  have h := ((hi.mul_const z).mul hS).sub (((hi.pow 2).const_mul b).mul hL)
  convert h using 1
  · funext t
    unfold slopeLikeA
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,id_eq]
    ring
  · simp only [slopeLikeA_t,slAS,slAL,Pi.pow_apply,Pi.mul_apply,id_eq]
    ring

theorem slopeLikeA_obs_deriv (b u z : ℝ) :
    HasDerivAt (slopeLikeA b u) (u*slopeLikeT b u z) z := by
  have hi := hasDerivAt_id z
  have h := ((hi.mul (gapLikelihoodOdd_obs_deriv b u z)).sub
    ((gapLikelihood_obs_deriv b u z).const_mul (b*u))).const_mul u
  convert h using 1
  simp only [slopeLikeT,Pi.mul_apply,id_eq]
  ring

theorem slopeLikeT_obs_deriv (b u z : ℝ) :
    HasDerivAt (slopeLikeT b u) (slopeLikeT_z b u z) z := by
  have hS := gapLikelihoodOdd_obs_deriv b u z
  have hL := gapLikelihood_obs_deriv b u z
  have hi := hasDerivAt_id z
  have h := hS.add (((hi.mul hL).sub (hS.const_mul (b*u))).const_mul (b*u))
  convert h using 1
  simp only [slopeLikeT_z,slZS,slZL,id_eq]
  ring

def slopeEntropyDensity (b w u z : ℝ) : ℝ :=
  let L := gapLikelihood b u z
  phi z*(b*slopeLikeA b u z*(1+slopeEntropyLog w L)-2*slopeCorrEntropy w L)

def slopeEntropyFluxInner (b w u z : ℝ) : ℝ :=
  let L := gapLikelihood b u z
  let S := gapLikelihoodOdd b u z
  slopeLikeT b u z*(1+slopeEntropyLog w L)+b*S*slopeLikeA b u z*slopeEntropyLogD w L-
    2*S*slopeEntropyLog w L

def slopeEntropyFlux (b w u z : ℝ) : ℝ := b*phi z*slopeEntropyFluxInner b w u z

def slopeEntropyDensity_t (b w u z : ℝ) : ℝ :=
  let L := gapLikelihood b u z
  let A := slopeLikeA b u z
  let H := slopeEntropyLog w L
  phi z*(b*(slopeLikeA_t b u z*(1+H)+A*slopeEntropyLogD w L*slAL b u z)-2*H*slAL b u z)

def slopeEntropyFlux_z (b w u z : ℝ) : ℝ :=
  let L := gapLikelihood b u z
  let S := gapLikelihoodOdd b u z
  let A := slopeLikeA b u z
  let T := slopeLikeT b u z
  let H := slopeEntropyLog w L
  let d := slopeEntropyLogD w L
  let dd := -1/L^2+w^2/(gapMix w L)^2
  b*phi z*(-z*slopeEntropyFluxInner b w u z +
    slopeLikeT_z b u z*(1+H)+T*d*slZL b u z +
    b*(slZS b u z*A*d+S*(u*T)*d+S*A*dd*slZL b u z) -
    2*(slZS b u z*H+S*d*slZL b u z))

theorem slopeEntropyDensity_time_hasDerivAt {b w u z : ℝ} (hw : w ∈ Ioo 0 1) :
    HasDerivAt (fun t ↦ slopeEntropyDensity b w t z) (slopeEntropyDensity_t b w u z) u := by
  have hL := gapLikelihood_time_deriv b u z
  have hA := slopeLikeA_time_deriv b u z
  have hH := (slopeEntropyLog_hasDerivAt hw (gapLikelihood_pos b u z)).comp u hL
  have hC := (slopeCorrEntropy_hasDerivAt hw (gapLikelihood_pos b u z)).comp u hL
  have H := (((hA.const_mul b).mul (hH.const_add 1)).sub (hC.const_mul 2)).const_mul (phi z)
  convert H using 1
  simp only [slopeEntropyDensity_t,slAL,Pi.add_apply,Pi.mul_apply,Function.comp_apply]
  ring

theorem slopeEntropyFlux_obs_hasDerivAt {b w u z : ℝ} (hw : w ∈ Ioo 0 1) :
    HasDerivAt (slopeEntropyFlux b w u) (slopeEntropyFlux_z b w u z) z := by
  have hL := gapLikelihood_obs_deriv b u z
  have hS := gapLikelihoodOdd_obs_deriv b u z
  have hA := slopeLikeA_obs_deriv b u z
  have hT := slopeLikeT_obs_deriv b u z
  have hH := (slopeEntropyLog_hasDerivAt hw (gapLikelihood_pos b u z)).comp z hL
  have hd := (slopeEntropyLogD_hasDerivAt hw (gapLikelihood_pos b u z)).comp z hL
  have hF := ((hT.mul (hH.const_add 1)).add (((hS.const_mul b).mul hA).mul hd)).sub
    ((hS.const_mul 2).mul hH)
  have h := (((hasDerivAt_phi z).const_mul b).mul hF)
  convert h using 1
  simp only [slopeEntropyFlux_z,slopeEntropyFluxInner,slZL,slZS,Function.comp_apply,
    Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  ring

theorem slopeEntropy_divergence {b w u z : ℝ} (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    b^3*realAppendixKernel 1 b b w u z =
      slopeEntropyDensity_t b w u z+slopeEntropyFlux_z b w u z := by
  rw [contactSlope_likelihood_form hu hw]
  have hp := (gapMix_pos hw (gapLikelihood_pos b u z)).ne'
  have hl := (gapLikelihood_pos b u z).ne'
  simp only [slopeEntropyDensity_t,slopeEntropyFlux_z,slopeEntropyFluxInner,slopeLikeA_t,
    slopeLikeT_z,slopeLikeA,slopeLikeT,slopeLikeDelta,slAL,slAS,slZL,slZS,slopeEntropyLogD]
  field_simp [hp,hl]
  unfold gapMix
  ring

#print axioms slopeEntropyDensity_time_hasDerivAt
#print axioms slopeEntropyFlux_obs_hasDerivAt
#print axioms slopeEntropy_divergence
end
end MathProofs.SequentialRobustLearning
