import MathProofs.SequentialSlopeEntropyDivergenceW33

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 3500000

def riskMixRatio (b w u z : ℝ) : ℝ :=
  w*gapLikelihoodOdd b u z/gapMix w (gapLikelihood b u z)

def relRiskH (a b w u z : ℝ) : ℝ :=
  Real.log (gapLikelihood a u z)-Real.log (gapMix w (gapLikelihood b u z))

def relRiskEntropy (a b w u z : ℝ) : ℝ :=
  phi z*gapLikelihood a u z*relRiskH a b w u z

def relRiskFluxCore (a b w u z : ℝ) : ℝ :=
  a*gapLikelihoodOdd a u z*(1+relRiskH a b w u z) -
    b*gapLikelihood a u z*riskMixRatio b w u z

def relRiskFlux (a b w u z : ℝ) : ℝ := phi z*relRiskFluxCore a b w u z

def relRiskEntropy_t (a b w u z : ℝ) : ℝ :=
  let A := gapLikelihood a u z
  let M := gapMix w (gapLikelihood b u z)
  phi z*(slAL a u z*(1+relRiskH a b w u z)-A*w*slAL b u z/M)

def relRiskFlux_z (a b w u z : ℝ) : ℝ :=
  let A := gapLikelihood a u z
  let T := gapLikelihoodOdd a u z
  let B := gapLikelihood b u z
  let U := gapLikelihoodOdd b u z
  let M := gapMix w B
  phi z*(-z*relRiskFluxCore a b w u z +
    a*(a*u*A)*(1+relRiskH a b w u z) +
    a*T*(a*u*T/A-b*w*u*U/M) -
    b*((a*u*T)*(w*U/M)+A*(w*(b*u*B)*M-w*U*(w*(b*u*U)))/M^2))

private theorem relMix_time {b w u z : ℝ} :
    HasDerivAt (fun t ↦ gapMix w (gapLikelihood b t z)) (w*slAL b u z) u := by
  simpa only [gapMix,slAL,add_comm] using
    ((gapLikelihood_time_deriv b u z).const_mul w).const_add (1-w)

private theorem relMix_obs {b w u z : ℝ} :
    HasDerivAt (fun t ↦ gapMix w (gapLikelihood b u t)) (w*(b*u*gapLikelihoodOdd b u z)) z := by
  simpa only [gapMix,add_comm] using
    ((gapLikelihood_obs_deriv b u z).const_mul w).const_add (1-w)

theorem relRiskEntropy_time {a b w u z : ℝ} (hw : w ∈ Ioo 0 1) :
    HasDerivAt (fun t ↦ relRiskEntropy a b w t z) (relRiskEntropy_t a b w u z) u := by
  have ha := gapLikelihood_time_deriv a u z
  have hA := (gapLikelihood_pos a u z).ne'
  have hM := (gapMix_pos hw (gapLikelihood_pos b u z)).ne'
  have hH := ((Real.hasDerivAt_log hA).comp u ha).sub
    ((Real.hasDerivAt_log hM).comp u (relMix_time (b:=b) (w:=w) (z:=z)))
  convert ((ha.mul hH).const_mul (phi z)) using 1
  · funext t
    unfold relRiskEntropy relRiskH
    simp only [Function.comp_apply,id_eq,Pi.mul_apply,Pi.sub_apply]
    ring
  · dsimp [relRiskEntropy_t, relRiskH, slAL]
    field_simp [hA,hM]
    ring

theorem relRiskFlux_obs {a b w u z : ℝ} (hw : w ∈ Ioo 0 1) :
    HasDerivAt (relRiskFlux a b w u) (relRiskFlux_z a b w u z) z := by
  have ha := gapLikelihood_obs_deriv a u z
  have ht := gapLikelihoodOdd_obs_deriv a u z
  have hu := gapLikelihoodOdd_obs_deriv b u z
  have hm := relMix_obs (b:=b) (w:=w) (u:=u) (z:=z)
  have hA := (gapLikelihood_pos a u z).ne'
  have hM := (gapMix_pos hw (gapLikelihood_pos b u z)).ne'
  have hH := ((Real.hasDerivAt_log hA).comp z ha).sub ((Real.hasDerivAt_log hM).comp z hm)
  have hF := (hu.const_mul w).div hm hM
  have hx := (((ht.const_mul a).mul (hH.const_add 1)).sub ((ha.mul hF).const_mul b))
  convert (hasDerivAt_phi z).mul hx using 1
  · funext t
    unfold relRiskFlux relRiskFluxCore relRiskH riskMixRatio
    simp only [Function.comp_apply,id_eq,Pi.mul_apply,Pi.div_apply,Pi.sub_apply]
    ring
  · simp only [relRiskFlux_z,relRiskFluxCore,relRiskH,riskMixRatio,Function.comp_apply,id_eq,
      Pi.mul_apply,Pi.div_apply,Pi.sub_apply]
    field_simp [hA,hM]
    ring

theorem relative_entropy_drift_square {a b w u z : ℝ} (hw : w ∈ Ioo 0 1) :
    relRiskEntropy_t a b w u z + relRiskFlux_z a b w u z =
      u*phi z*gapLikelihood a u z *
        (a*gapLikelihoodOdd a u z/gapLikelihood a u z-b*riskMixRatio b w u z)^2 := by
  have ha := (gapLikelihood_pos a u z).ne'
  have hm := (gapMix_pos hw (gapLikelihood_pos b u z)).ne'
  simp only [relRiskEntropy_t,relRiskFlux_z,relRiskFluxCore,riskMixRatio,slAL]
  field_simp [ha,hm]
  unfold gapMix
  ring

#print axioms relRiskEntropy_time
#print axioms relRiskFlux_obs
#print axioms relative_entropy_drift_square
end
end MathProofs.SequentialRobustLearning
