import MathProofs.WassersteinGaussianLabelJointTime
import MathProofs.WassersteinGaussianSourceLabelRenorm

/-! A measurable representative of the actual label slope on every
positive heat-time slab. The formula is jointly measurable, rather than
only measurable separately in source and time. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff ENNReal NNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def realHeatSourceFlux {d q : ℕ} (κ : Kernel (Coord d) (Coord q))
    (v : Phase d q → Coord q) (j : Fin q) (x : Coord d) (t : ℝ) (z : Coord q) : ℝ :=
  ∫ y, gaussianRealHeatKernel t y z * v (x,y) j ∂κ x

theorem realHeatSourceFlux_measurable {d q : ℕ} (κ : Kernel (Coord d) (Coord q))
    [IsMarkovKernel κ] {v : Phase d q → Coord q} (mv : Measurable v) (j : Fin q) :
    Measurable (fun p : (Coord d × ℝ) × Coord q ↦ realHeatSourceFlux κ v j p.1.1 p.1.2 p.2) := by
  let A := (Coord d × ℝ) × Coord q
  let B := A × Coord q
  let fromX : A → Coord d := fun p ↦ p.1.1
  have mX : Measurable fromX := measurable_fst.comp measurable_fst
  let t : B → ℝ := fun p ↦ p.1.1.2
  have mt : Measurable t := measurable_snd.comp (measurable_fst.comp measurable_fst)
  let dd (j : Fin q) (p : B) := p.1.2 j-p.2 j
  have md (j : Fin q) : Measurable (dd j) :=
    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).sub
      ((measurable_pi_apply j).comp measurable_snd)
  let G (p : B) := gaussianRealHeatKernel (t p) p.2 p.1.2
  have mG : Measurable G := by
    unfold G gaussianRealHeatKernel heatNormalizingConstant
    exact (((mt.const_mul (4*Real.pi)).sqrt).inv.pow_const _).mul
      (((Finset.measurable_sum _ fun j _ ↦ (md j).pow_const 2).neg.div (mt.const_mul 4)).exp)
  have mV : Measurable (fun p : B ↦ v (p.1.1.1,p.2) j) :=
    (measurable_pi_apply j).comp (mv.comp ((mX.comp measurable_fst).prodMk measurable_snd))
  let η := κ.comap fromX mX
  have K := StronglyMeasurable.integral_kernel_prod_right (κ:=η)
    (f:=fun p y ↦ G (p,y)*v (p.1.1,y) j) (mG.mul mV).stronglyMeasurable
  simpa only [η,Kernel.comap_apply,fromX,G,t,realHeatSourceFlux] using K.measurable

def realHeatSourceLabelPairing {d q : ℕ} (μ ν : Kernel (Coord d) (Coord q))
    (v : Phase d q → Coord q) (x : Coord d) (t : ℝ) : ℝ :=
  let κ := equalKernel μ ν
  let r := realHeatDensity (κ x) t
  let h := realHeatLabelRatio (μ x) (ν x) t
  ∑ j : Fin q, ∫ z, 2*(((1/2:ℝ)*realHeatDensityTargetJet (μ x) t j z -
    h z*realHeatDensityTargetJet (κ x) t j z)/r z) *
    ((1/2:ℝ)*realHeatSourceFlux μ v j x t z - h z*realHeatSourceFlux κ v j x t z)

theorem realHeatSourceLabelPairing_measurable {d q : ℕ} (μ ν : Kernel (Coord d) (Coord q))
    [IsMarkovKernel μ] [IsMarkovKernel ν] {v : Phase d q → Coord q} (mv : Measurable v) :
    Measurable (fun p : Coord d × ℝ ↦ realHeatSourceLabelPairing μ ν v p.1 p.2) := by
  obtain ⟨mP,mJ⟩ := realHeatDensity_joint_measurable μ
  obtain ⟨mR,mI⟩ := realHeatDensity_joint_measurable (equalKernel μ ν)
  have mH := (mP.const_mul (1/2:ℝ)).div mR
  apply Finset.measurable_sum
  intro j _
  have mA := realHeatSourceFlux_measurable μ mv j
  have mB := realHeatSourceFlux_measurable (equalKernel μ ν) mv j
  have mQ := ((((mJ j).const_mul (1/2:ℝ)).sub (mH.mul (mI j))).div mR).const_mul (2:ℝ)
  have mC := (mA.const_mul (1/2:ℝ)).sub (mH.mul mB)
  simpa only [realHeatSourceLabelPairing,realHeatLabelRatio,equalKernel_apply] using
    ((mQ.mul mC).stronglyMeasurable.integral_prod_right' (ν:=(volume : Measure (Coord q)))).measurable

theorem realHeatLabelRatio_target_deriv {q : ℕ} (μ ν : Measure (Coord q))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 < t) (j : Fin q) (z : Coord q) :
    let M := equalMixture μ ν
    let h := realHeatLabelRatio μ ν t
    let r := realHeatDensity M t
    deriv (fun u ↦ h (Function.update z j u)) (z j) =
      ((1/2:ℝ)*realHeatDensityTargetJet μ t j z - h z*realHeatDensityTargetJet M t j z)/r z := by
  intro M h r
  let p (z : Coord q) := (1/2:ℝ)*realHeatDensity μ t z
  let s := Real.toNNReal t
  have hs : s ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  let k := gaussianHeatObservation (q:=q) s hs
  have Pa : realHeatDensity μ t = observationDensity k μ :=
    funext fun y ↦ realHeatDensity_eq_observation μ ht y
  have Rb : r = observationDensity k M :=
    funext fun y ↦ realHeatDensity_eq_observation M ht y
  have G := gaussian_convolution_hasDerivAt_target hs μ z j
  have F := gaussian_convolution_hasDerivAt_target hs M z j
  have Rp : 0 < r z := realHeatDensity_pos M ht z
  have A : HasDerivAt (fun u ↦ p (Function.update z j u))
      ((1/2:ℝ)*realHeatDensityTargetJet μ t j z) (z j) := by
    rw [realHeatDensityTargetJet_eq_deriv μ ht]
    dsimp only [p]
    rw [Pa]
    exact (G.congr_deriv G.deriv.symm).const_mul (1/2:ℝ)
  have B : HasDerivAt (fun u ↦ r (Function.update z j u))
      (realHeatDensityTargetJet M t j z) (z j) := by
    rw [realHeatDensityTargetJet_eq_deriv M ht]
    change HasDerivAt (fun u ↦ r (Function.update z j u))
      (deriv (fun u ↦ r (Function.update z j u)) (z j)) (z j)
    rw [Rb]
    exact F.congr_deriv F.deriv.symm
  have H := A.div B (by rw [Function.update_eq_self]; exact Rp.ne')
  rw [Function.update_eq_self] at H
  change deriv (fun u ↦ p (Function.update z j u)/r (Function.update z j u)) (z j) =
    ((1/2:ℝ)*realHeatDensityTargetJet μ t j z -
      (p z/r z)*realHeatDensityTargetJet M t j z)/r z
  have J : deriv (fun u ↦ p (Function.update z j u)/r (Function.update z j u)) (z j) =
      ((1/2:ℝ)*realHeatDensityTargetJet μ t j z*r z -
        p z*realHeatDensityTargetJet M t j z)/r z^2 := H.deriv
  rw [J]
  field_simp [Rp.ne']
  left
  ring

theorem realHeatSourceLabelPairing_agrees {d q : ℕ}
    (μ ν : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] [IsMarkovKernel ν]
    (v : Fin d → Phase d q → Coord q) (i : Fin d) (x : Coord d) {t : ℝ} (ht : 0 < t) :
    realHeatSourceLabelPairing μ ν (v i) x t =
      gaussianSourceLabelFluxPairing (s:=Real.toNNReal t) (Real.toNNReal_pos.mpr ht).ne' μ ν v i x := by
  let s := Real.toNNReal t
  have hs : s ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  let k := gaussianHeatObservation (q:=q) s hs
  let M := equalMixture (μ x) (ν x)
  have hr (z) : realHeatDensity M t z = observationDensity k M z :=
    realHeatDensity_eq_observation M ht z
  have hh : realHeatLabelRatio (μ x) (ν x) t = observationPredictor k M (mixtureLabel (μ x) (ν x)) := by
    funext z
    rw [gaussianActualLabel_posterior hs (μ x) (ν x)]
    change (1/2:ℝ)*realHeatDensity (μ x) t z / realHeatDensity M t z = _
    rw [hr, realHeatDensity_eq_observation (μ x) ht]
  have jf (κ : Kernel (Coord d) (Coord q)) (j : Fin q) (z : Coord q) :
      realHeatSourceFlux κ (v i) j x t z = observationFlux k (κ x) (fun y ↦ v i (x,y) j) z := by
    apply integral_congr_ae
    exact Eventually.of_forall fun y ↦ by
      change gaussianRealHeatKernel t y z * v i (x,y) j = gaussianHeatDensity s (y,z) * v i (x,y) j
      rw [← gaussianRealHeatKernel_agrees, Real.coe_toNNReal _ ht.le]
  unfold realHeatSourceLabelPairing gaussianSourceLabelFluxPairing
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    simp only [equalKernel_apply,jf]
    rw [← realHeatLabelRatio_target_deriv (μ x) (ν x) ht j z, hh]

#print axioms realHeatSourceLabelPairing_measurable
#print axioms realHeatSourceLabelPairing_agrees
end
end WassersteinHarmonicMapUniqueness
