import MathProofs.WassersteinGaussianHeatedL2
import MathProofs.WassersteinGaussianEntropyFluxWeak

/-! The old conditional velocity and the actual tilted velocity give
the exact pointwise heat-defect inequality on each source fiber. -/
open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped NNReal ENNReal BigOperators ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def gaussianUntiltedVelocity {d q : ℕ} (b : Coord d → ℝ)
    (κ : Kernel (Coord d) (Coord q)) (v : Fin d → Phase d q → Coord q)
    (i : Fin d) (p : Phase d q) (j : Fin q) : ℝ :=
  if 0 < b p.1 then
    let τ (x : Coord d) := (b x)^2
    gaussianSourceWeighted τ κ (fun u ↦ v i u j) p.1 p.2 /
      gaussianSourceDensity τ κ p.1 p.2
  else v i p j

theorem gaussianUntiltedVelocity_measurable {d q : ℕ} {b : Coord d → ℝ}
    (hb : ContDiff ℝ ∞ b) (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ]
    {v : Fin d → Phase d q → Coord q} (i : Fin d) (j : Fin q) (mv : Measurable (v i)) :
    Measurable (fun p ↦ gaussianUntiltedVelocity b κ v i p j) := by
  let τ (x : Coord d) := (b x)^2
  have hτ : ContDiff ℝ ∞ τ := hb.pow 2
  have Mρ := (gaussianSourceDensity_and_deriv_measurable κ τ hτ v i mv).1
  have Mv := gaussianSourceWeighted_joint_measurable κ hτ.continuous.measurable
    ((measurable_pi_apply j).comp mv)
  have MO : MeasurableSet {p : Phase d q | 0 < b p.1} :=
    (isOpen_lt continuous_const (hb.continuous.comp continuous_fst)).measurableSet
  exact (Mv.div Mρ).ite MO ((measurable_pi_apply j).comp mv)

theorem gaussianUntiltedVelocity_positive {d q : ℕ} {b : Coord d → ℝ}
    (κ : Kernel (Coord d) (Coord q)) (v : Fin d → Phase d q → Coord q)
    (i : Fin d) (x : Coord d) (z : Coord q) (hx : 0 < b x) (j : Fin q) :
    let s := amplitudeHeatTime (b x)
    let hs : s ≠ 0 := by
      intro e
      exact (sq_pos_of_ne_zero hx.ne').ne' (congrArg (fun t : ℝ≥0 ↦ (t:ℝ)) e)
    gaussianUntiltedVelocity b κ v i (x,z) j =
      observationPredictor (gaussianHeatObservation s hs) (κ x) (fun y ↦ v i (x,y) j) z := by
  intro s hs
  let τ (x : Coord d) := (b x)^2
  have kk : gaussianSourceWeighted τ κ (fun p ↦ v i p j) x z =
        observationFlux (gaussianHeatObservation s hs) (κ x) (fun y ↦ v i (x,y) j) z := by
    unfold gaussianSourceWeighted observationFlux
    apply integral_congr_ae
    exact Eventually.of_forall fun y ↦ congrArg (fun w ↦ w*v i (x,y) j)
      (gaussianRealHeatKernel_agrees s y z)
  have r : gaussianSourceDensity τ κ x z = observationDensity (gaussianHeatObservation s hs) (κ x) z := by
    unfold gaussianSourceDensity observationDensity
    apply integral_congr_ae
    exact Eventually.of_forall fun y ↦ gaussianRealHeatKernel_agrees s y z
  simp only [gaussianUntiltedVelocity,hx,if_true]
  change gaussianSourceWeighted τ κ _ x z/gaussianSourceDensity τ κ x z = _
  rw [kk,r,observationPredictor]

def gaussianSourceFiberDefect {d q : ℕ} (b : Coord d → ℝ)
    (κ : Kernel (Coord d) (Coord q)) (v : Fin d → Phase d q → Coord q)
    (i : Fin d) (j : Fin q) (x : Coord d) : ℝ :=
  (∫ y, (v i (x,y) j)^2 ∂κ x) -
    ∫ z, (gaussianUntiltedVelocity b κ v i (x,z) j)^2
      ∂latentHeatKernel b κ (heatNoise q 1) x

theorem gaussianSourceFiberDefect_positive {d q : ℕ} {b : Coord d → ℝ}
    (hb : Measurable b) (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ]
    (v : Fin d → Phase d q → Coord q) (i : Fin d) (x : Coord d) (hx : 0 < b x) (j : Fin q) :
    let s := amplitudeHeatTime (b x)
    let hs : s ≠ 0 := by
      intro e
      exact (sq_pos_of_ne_zero hx.ne').ne' (congrArg (fun t : ℝ≥0 ↦ (t:ℝ)) e)
    gaussianSourceFiberDefect b κ v i j x = (∫ y, (v i (x,y) j)^2 ∂κ x) -
      ∫ z, (observationPredictor (gaussianHeatObservation s hs) (κ x) (fun y ↦ v i (x,y) j) z)^2
        ∂actualHeatLaw hs (κ x) := by
  intro s hs
  unfold gaussianSourceFiberDefect
  have eη : latentHeatKernel b κ (heatNoise q 1) x = actualHeatLaw hs (κ x) :=
    latentHeatKernel_eq_actualHeatLaw hb κ x hx
  rw [eη]
  simp_rw [gaussianUntiltedVelocity_positive κ v i x _ hx j]
  rfl

theorem gaussianSourceFiberDefect_controls {d q : ℕ} {b : Coord d → ℝ}
    (hb : ContDiff ℝ ∞ b) (hb0 : ∀ x, 0 ≤ b x)
    (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ]
    {v : Fin d → Phase d q → Coord q} (i : Fin d) (x : Coord d)
    (mV : ∀ j : Fin q, Measurable (fun y ↦ v i (x,y) j))
    (iV : ∀ j : Fin q, MemLp (fun y ↦ v i (x,y) j) 2 (κ x))
    (iY : ∀ j : Fin q, MemLp (fun y : Coord q ↦ y j) 2 (κ x)) :
    let τ (x : Coord d) := (b x)^2
    let a := fderiv ℝ τ x (Pi.single i 1)
    let η := latentHeatKernel b κ (heatNoise q 1) x
    let W (j : Fin q) (z : Coord q) := gaussianHeatedVelocity b κ v i (x,z) j
    (∀ j : Fin q, 0 ≤ gaussianSourceFiberDefect b κ v i j x ∧
      gaussianSourceFiberDefect b κ v i j x ≤ ∫ y, (v i (x,y) j)^2 ∂κ x) ∧
    (1/2:ℝ)*(∑ j,gaussianSourceFiberDefect b κ v i j x) ≤
      (1/2:ℝ)*(∑ j, ((∫ y, (v i (x,y) j)^2 ∂κ x) - (∫ z, (W j z)^2 ∂η))) -
        a*gaussianSourceEntropyFlux τ κ v i x := by
  intro τ a η W
  letI := heatNoise_probability q (show (1:ℝ≥0) ≠ 0 by norm_num)
  by_cases hx : 0 < b x
  · let s := amplitudeHeatTime (b x)
    have hs : s ≠ 0 := by
      intro h
      exact (sq_pos_of_ne_zero hx.ne').ne' (congrArg (fun t : ℝ≥0 ↦ (t:ℝ)) h)
    let L := actualHeatLaw hs (κ x)
    let P (j : Fin q) := observationPredictor (gaussianHeatObservation s hs) (κ x) (fun y ↦ v i (x,y) j)
    let S (j : Fin q) := gaussianObservedScore hs (κ x) j
    let J (j : Fin q) (z : Coord q) := gaussianEffectiveFlux hs (κ x) (fun y ↦ v i (x,y)) a z j
    let O (j : Fin q) := ∫ y, (v i (x,y) j)^2 ∂κ x
    have eη : η = L := latentHeatKernel_eq_actualHeatLaw hb.continuous.measurable κ x hx
    have ew (j : Fin q) (z : Coord q) : W j z = P j z-a*S j z :=
      gaussianHeatedVelocity_positive κ v i x z hx j
    have ek (j : Fin q) : gaussianSourceFiberDefect b κ v i j x = O j-(∫ z, (P j z)^2 ∂L) :=
      gaussianSourceFiberDefect_positive hb.continuous.measurable κ v i x hx j
    refine ⟨fun j ↦ ?_,?_⟩
    · rw [ek]
      exact ⟨sub_nonneg.mpr (gaussian_predictor_sq_le hs (κ x) (mV j) (iV j)),
        sub_le_self _ (integral_nonneg fun _ ↦ sq_nonneg _)⟩
    have HT : 0 < τ x := sq_pos_of_ne_zero hx.ne'
    have es : Real.toNNReal (τ x) = s := by
      apply NNReal.coe_injective
      exact Real.coe_toNNReal _ HT.le
    have flux : gaussianSourceEntropyFlux τ κ v i x = ∑ j, ∫ z, S j z*J j z := by
      rw [gaussianSourceEntropyFlux,dif_pos HT]
      let F (t : ℝ≥0) (ht : t ≠ 0) := ∑ j : Fin q,
        ∫ z, gaussianObservedScore ht (κ x) j z *
          gaussianEffectiveFlux ht (κ x) (fun y ↦ v i (x,y)) a z j
      have c {t u : ℝ≥0} (h : t=u) (ht : t ≠ 0) (hu : u ≠ 0) : F t ht = F u hu := by
        subst u
        rfl
      exact c es _ hs
    have F (j : Fin q) : (∫ z, W j z*S j z ∂L) = ∫ z, S j z*J j z := by
      change (∫ z, W j z*S j z ∂actualHeatLaw hs (κ x)) = _
      rw [actualHeatLaw_integral]
      apply integral_congr_ae
      exact Eventually.of_forall fun z ↦ by
        change actualHeatDensity hs (κ x) z*(W j z*S j z) = S j z*J j z
        have E : actualHeatDensity hs (κ x) z * W j z = J j z := by
          rw [ew]
          exact gaussian_affine_flux_rewrite hs (κ x) _ j ((iY j).integrable (by norm_num)) a z
        rw [← mul_assoc,E,mul_comm]
    have H (j : Fin q) : (1/2:ℝ)*gaussianSourceFiberDefect b κ v i j x ≤
        (1/2:ℝ)*(O j-(∫ z, (W j z)^2 ∂η))-a*(∫ z, S j z*J j z) := by
      have hp := observation_predictor_memLp_prob hs (κ x) (mV j) (iV j)
      have hS := gaussian_observed_score_memLp_prob hs (κ x) j (iY j)
      have D := tilted_energy_defect_integral hp hS a (O j)
      change (1/2:ℝ)*((∫ z, (P j z-a*S j z)^2 ∂L)-O j) =
        -(1/2:ℝ)*(O j-(∫ z, (P j z)^2 ∂L))-a*(∫ z, (P j z-a*S j z)*S j z ∂L)-
          (1/2:ℝ)*a^2*(∫ z, (S j z)^2 ∂L) at D
      simp_rw [← ew j,← ek j,F j] at D
      have C : 0 ≤ (1/2:ℝ)*a^2*(∫ z, (S j z)^2 ∂L) :=
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [eη]
      linarith
    rw [flux,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun j _ ↦ H j)
  · have bx : b x = 0 := le_antisymm (not_lt.mp hx) (hb0 x)
    have eη : η = κ x := latentHeatKernel_apply_zero hb.continuous.measurable κ (heatNoise q 1) x bx
    have K (j : Fin q) : gaussianSourceFiberDefect b κ v i j x = 0 := by
      unfold gaussianSourceFiberDefect
      change (∫ y, (v i (x,y) j)^2 ∂κ x) - ∫ z, (gaussianUntiltedVelocity b κ v i (x,z) j)^2 ∂η = 0
      simp [eη,gaussianUntiltedVelocity,hx]
    refine ⟨fun j ↦ ⟨by rw [K], by rw [K]; exact integral_nonneg fun _ ↦ sq_nonneg _⟩,?_⟩
    have flux : gaussianSourceEntropyFlux τ κ v i x = 0 := by simp [gaussianSourceEntropyFlux,τ,bx]
    simp [K,eη,W,gaussianHeatedVelocity_zero κ v i x _ bx,flux]

#print axioms gaussianSourceFiberDefect_controls
end
end WassersteinHarmonicMapUniqueness
