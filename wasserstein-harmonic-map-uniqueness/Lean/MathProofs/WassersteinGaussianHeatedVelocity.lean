import MathProofs.WassersteinGaussianSourceJointMeasurable
import MathProofs.WassersteinHeatKernelScale
import MathProofs.WassersteinGaussianFisher

/-! Explicit measurable variable-time tilted velocity on the observed
phase law. At zero amplitude it is the original velocity, not a
density quotient for a possibly singular law. -/
open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped NNReal ENNReal BigOperators ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def gaussianSourceWeighted {d q : ℕ} (τ : Coord d → ℝ) (κ : Kernel (Coord d) (Coord q))
    (F : Phase d q → ℝ) (x : Coord d) (z : Coord q) : ℝ :=
  ∫ y, gaussianRealHeatKernel (τ x) y z*F (x,y) ∂κ x

theorem gaussianSourceWeighted_joint_measurable {d q : ℕ}
    (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ] {τ : Coord d → ℝ}
    (hτ : Measurable τ) {F : Phase d q → ℝ} (hF : Measurable F) :
    Measurable (Function.uncurry (gaussianSourceWeighted τ κ F)) := by
  let S := (Coord d × Coord q) × Coord q
  let η : Kernel (Coord d × Coord q) (Coord q) := κ.comap Prod.fst measurable_fst
  let t (p : S) := τ p.1.1
  let G (p : S) := gaussianRealHeatKernel (t p) p.2 p.1.2
  let f (p : S) := G p * F (p.1.1,p.2)
  have mt : Measurable t := hτ.comp (measurable_fst.comp measurable_fst)
  have δ (j : Fin q) : Measurable (fun p : S ↦ p.1.2 j-p.2 j) :=
    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).sub
      ((measurable_pi_apply j).comp measurable_snd)
  have mG : Measurable G := by
    unfold G gaussianRealHeatKernel heatNormalizingConstant
    exact (((mt.const_mul (4*Real.pi)).sqrt).inv.pow_const _).mul
      (((Finset.measurable_sum _ fun j _ ↦ (δ j).pow_const 2).neg.div (mt.const_mul 4)).exp)
  have mf : Measurable f := mG.mul
    (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have I := (StronglyMeasurable.integral_kernel_prod_right (κ:=η)
    (f:=fun p y ↦ f (p,y)) mf.stronglyMeasurable).measurable
  simpa only [η,Kernel.comap_apply,gaussianSourceWeighted,f,G,t,Function.uncurry] using I

def gaussianHeatedVelocity {d q : ℕ} (b : Coord d → ℝ)
    (κ : Kernel (Coord d) (Coord q)) (v : Fin d → Phase d q → Coord q)
    (i : Fin d) (p : Phase d q) (j : Fin q) : ℝ :=
  if 0 < b p.1 then
    let τ (x : Coord d) := (b x)^2
    let ρ := gaussianSourceDensity τ κ p.1 p.2
    let a := fderiv ℝ τ p.1 (Pi.single i 1)
    gaussianSourceWeighted τ κ (fun u ↦ v i u j) p.1 p.2/ρ -
      a*((2*τ p.1)⁻¹*(gaussianSourceWeighted τ κ (fun u ↦ u.2 j) p.1 p.2/ρ-p.2 j))
  else v i p j

theorem gaussianHeatedVelocity_measurable {d q : ℕ} {b : Coord d → ℝ} (hb : ContDiff ℝ ∞ b)
    (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ] {v : Fin d → Phase d q → Coord q}
    (i : Fin d) (mv : Measurable (v i)) : Measurable (gaussianHeatedVelocity b κ v i) := by
  let τ (x : Coord d) := (b x)^2
  have hτ : ContDiff ℝ ∞ τ := hb.pow 2
  have Mρ := (gaussianSourceDensity_and_deriv_measurable κ τ hτ v i mv).1
  have Mτ : Measurable (fun p : Phase d q ↦ 2*τ p.1) :=
    (hτ.continuous.measurable.comp measurable_fst).const_mul 2
  have Ma : Measurable (fun p : Phase d q ↦ fderiv ℝ τ p.1 (Pi.single i 1)) :=
    (((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
      (hτ.continuous_fderiv (by simp))).comp continuous_fst).measurable
  apply measurable_pi_lambda
  intro j
  have Mv := gaussianSourceWeighted_joint_measurable κ hτ.continuous.measurable ((measurable_pi_apply j).comp mv)
  have My := gaussianSourceWeighted_joint_measurable κ hτ.continuous.measurable ((measurable_pi_apply j).comp measurable_snd)
  have ms := Mτ.inv.mul ((My.div Mρ).sub ((measurable_pi_apply j).comp measurable_snd))
  have MO : MeasurableSet {p : Phase d q | 0 < b p.1} :=
    (isOpen_lt continuous_const (hb.continuous.comp continuous_fst)).measurableSet
  exact ((Mv.div Mρ).sub (Ma.mul ms)).ite MO ((measurable_pi_apply j).comp mv)

theorem gaussianHeatedVelocity_zero {d q : ℕ} {b : Coord d → ℝ}
    (κ : Kernel (Coord d) (Coord q)) (v : Fin d → Phase d q → Coord q)
    (i : Fin d) (x : Coord d) (z : Coord q) (hx : b x = 0) :
    gaussianHeatedVelocity b κ v i (x,z) = v i (x,z) := by
  funext j
  simp [gaussianHeatedVelocity,hx]

theorem gaussianHeatedVelocity_positive {d q : ℕ} {b : Coord d → ℝ}
    (κ : Kernel (Coord d) (Coord q)) (v : Fin d → Phase d q → Coord q)
    (i : Fin d) (x : Coord d) (z : Coord q) (hx : 0 < b x) (j : Fin q) :
    let s := amplitudeHeatTime (b x)
    let hs : s ≠ 0 := by
      intro e
      exact (sq_pos_of_ne_zero hx.ne').ne' (congrArg (fun t : ℝ≥0 ↦ (t:ℝ)) e)
    let a := fderiv ℝ (fun z ↦ (b z)^2) x (Pi.single i 1)
    gaussianHeatedVelocity b κ v i (x,z) j =
      observationPredictor (gaussianHeatObservation s hs) (κ x) (fun y ↦ v i (x,y) j) z -
        a*gaussianObservedScore hs (κ x) j z := by
  intro s hs a
  let τ (x : Coord d) := (b x)^2
  have kk (F : Phase d q → ℝ) :
      gaussianSourceWeighted τ κ F x z =
        observationFlux (gaussianHeatObservation s hs) (κ x) (fun y ↦ F (x,y)) z := by
    unfold gaussianSourceWeighted observationFlux
    apply integral_congr_ae
    exact Eventually.of_forall fun y ↦ congrArg (fun w ↦ w*F (x,y))
      (gaussianRealHeatKernel_agrees s y z)
  have r : gaussianSourceDensity τ κ x z = observationDensity (gaussianHeatObservation s hs) (κ x) z := by
    unfold gaussianSourceDensity observationDensity
    apply integral_congr_ae
    exact Eventually.of_forall fun y ↦ gaussianRealHeatKernel_agrees s y z
  simp only [gaussianHeatedVelocity,hx,if_true]
  change gaussianSourceWeighted τ κ _ x z/gaussianSourceDensity τ κ x z -
    a*((2*(s:ℝ))⁻¹*(gaussianSourceWeighted τ κ _ x z/gaussianSourceDensity τ κ x z-z j)) = _
  simp only [kk,r,observationPredictor,gaussianObservedScore]

#print axioms gaussianHeatedVelocity_measurable
#print axioms gaussianHeatedVelocity_positive
end
end WassersteinHarmonicMapUniqueness
