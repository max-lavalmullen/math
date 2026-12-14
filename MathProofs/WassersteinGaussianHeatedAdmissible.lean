import MathProofs.WassersteinGaussianHeatedPhasePairing

/-! The formula with the exact conditioned, not raw latent, kinetic
energy is an admissible ambient velocity across both time branches. -/
open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped NNReal ENNReal BigOperators ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem kineticAction_eq_coordinate_integrals {d q : ℕ} {Ω : Set (Coord d)}
    {κ : Kernel (Coord d) (Coord q)} {w : Fin d → Phase d q → Coord q}
    (h : ∀ (i : Fin d) (j : Fin q), MemLp (fun p ↦ w i p j) 2 (phaseMeasure Ω κ)) :
    kineticAction Ω κ w = ENNReal.ofReal ((1/2:ℝ)*∑ i : Fin d, ∑ j : Fin q,
      ∫ z, (w i z j)^2 ∂phaseMeasure Ω κ) := by
  let ν := phaseMeasure Ω κ
  have hI (i : Fin d) (j : Fin q) : Integrable (fun p ↦ (w i p j)^2) ν :=
    (memLp_two_iff_integrable_sq (h i j).aestronglyMeasurable).mp (h i j)
  have hS : Integrable (fun p ↦ ∑ i : Fin d, ∑ j : Fin q, (w i p j)^2) ν :=
    integrable_finset_sum Finset.univ (fun i _ ↦ integrable_finset_sum Finset.univ (fun j _ ↦ hI i j))
  have h₀ : 0 ≤ᵐ[ν] (fun p ↦ ∑ i : Fin d, ∑ j : Fin q, (w i p j)^2) :=
    Eventually.of_forall (fun p ↦ Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
  have I : (∫ z, ∑ i : Fin d, ∑ j : Fin q, (w i z j)^2 ∂ν) =
      ∑ i : Fin d, ∑ j : Fin q, ∫ z, (w i z j)^2 ∂ν := by
    rw [integral_finset_sum _ (fun i _ ↦ integrable_finset_sum Finset.univ (fun j _ ↦ hI i j))]
    exact Finset.sum_congr rfl (fun i _ ↦ integral_finset_sum _ (fun j _ ↦ hI i j))
  have P : ENNReal.ofReal ((1:ℝ)/2) = (1/2:ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
    norm_num
  rw [kineticAction,ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/2:ℝ)),P,← I,
    ofReal_integral_eq_lintegral_ofReal hS h₀]

theorem gaussianHeatedVelocity_admissible {d q : ℕ} {Ω : Set (Coord d)}
    {b : Coord d → ℝ} (hb : ContDiff ℝ ∞ b) (hb0 : ∀ x, 0 ≤ b x) (hbc : HasCompactSupport b)
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {D : Set (Coord q)} (hD : IsCompact D)
    (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    (mv : ∀ i, Measurable (v i)) :
    AdmissibleVelocity Ω (latentHeatKernel b κ (heatNoise q 1)) (gaussianHeatedVelocity b κ v) := by
  let ν := heatNoise q 1
  letI : IsProbabilityMeasure ν := heatNoise_probability q (show (1:ℝ≥0) ≠ 0 by norm_num)
  let ρ := phaseMeasure Ω κ
  let k := latentHeatKernel b κ ν
  let θ := phaseMeasure Ω k
  let T := latentPhaseMap (q:=q) b
  have hT : MeasurePreserving T (ρ.prod ν) θ := ⟨latentPhaseMap_measurable hb.continuous.measurable,
    (latentHeatKernel_phase_map hb.continuous.measurable κ ν Ω).symm⟩
  haveI : IsFiniteMeasure θ := by rw [← hT.map_eq]; infer_instance
  let w := gaussianHeatedVelocity b κ v
  have Mw (i : Fin d) : Measurable (w i) := gaussianHeatedVelocity_measurable hb κ i (mv i)
  have Hw (i : Fin d) (j : Fin q) : MemLp (fun p ↦ w i p j) 2 θ :=
    gaussianHeatedVelocity_phase_memLp hb hb0 hbc κ hv hD hκ i j (mv i)
  refine ⟨fun i ↦ (Mw i).aestronglyMeasurable,?_ ,?_⟩
  · rw [kineticAction_eq_coordinate_integrals Hw]
    exact ENNReal.ofReal_lt_top
  · intro i ψ hs hc hsrc
    let e : Coord d := Pi.single i 1
    let f (z : Phase d q) := fderiv ℝ ψ z (e,0)
    let g (j : Fin q) (z : Phase d q) := fderiv ℝ ψ z (0,Pi.single j 1)
    let V := latentHeatVelocity b v i
    have hν (j : Fin q) : MemLp (fun n : Coord q ↦ n j) 2 ν :=
      heatNoise_eval_memLp (show (1:ℝ≥0) ≠ 0 by norm_num) j
    have hV (j : Fin q) : MemLp (fun p ↦ V p j) 2 (ρ.prod ν) :=
      latentHeatVelocity_coordinate_memLp hν hv (hb.of_le (by simp)) hbc i j
    have mF : Measurable f := ((ContinuousLinearMap.apply ℝ ℝ (e,0)).continuous.comp
      (hs.continuous_fderiv (by simp))).measurable
    have mG (j : Fin q) : Measurable (g j) :=
      ((ContinuousLinearMap.apply ℝ ℝ (0,Pi.single j 1)).continuous.comp
        (hs.continuous_fderiv (by simp))).measurable
    have iF : Integrable f θ := (directionalTest_memLp θ ψ hs hc _).integrable (by norm_num)
    have iFT : Integrable (f ∘ T) (ρ.prod ν) := (hT.integrable_comp iF.aestronglyMeasurable).mpr iF
    have iG (j : Fin q) : MemLp (g j) 2 θ := directionalTest_memLp θ ψ hs hc _
    have hG (j : Fin q) : Integrable (fun z ↦ g j z*w i z j) θ := (iG j).integrable_mul (Hw i j)
    have hGX (j : Fin q) : Integrable (fun p ↦ g j (T p)*V p j) (ρ.prod ν) :=
      ((iG j).comp_measurePreserving hT).integrable_mul (hV j)
    have eqF (z : Phase d q) : fderiv ℝ ψ z (0,w i z) = ∑ j,g j z*w i z j :=
      apply_target_fderiv_as_coordinate_sum ψ z (w i z)
    have eqG (p : Phase d q × Coord q) : fderiv ℝ ψ (T p) (0,V p) = ∑ j,g j (T p)*V p j :=
      apply_target_fderiv_as_coordinate_sum ψ (T p) (V p)
    have form : (∫ z, f z+fderiv ℝ ψ z (0,w i z) ∂θ) =
        ∫ p, f (T p)+fderiv ℝ ψ (T p) (0,V p) ∂ρ.prod ν := by
      simp_rw [eqF,eqG]
      change (∫ z, f z+∑ j,g j z*w i z j ∂θ) =
        ∫ p, (f ∘ T) p+∑ j,g j (T p)*V p j ∂ρ.prod ν
      rw [integral_add iF (integrable_finset_sum _ (fun j _ ↦ hG j)),
        integral_add iFT (integrable_finset_sum _ (fun j _ ↦ hGX j)),
        integral_finset_sum _ (fun j _ ↦ hG j),integral_finset_sum _ (fun j _ ↦ hGX j)]
      have H := integral_map (μ:=ρ.prod ν) hT.measurable.aemeasurable (f:=f) mF.aestronglyMeasurable
      rw [hT.map_eq] at H
      rw [H]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have P := gaussianHeatedVelocity_phase_pairing hb hb0 hbc κ hv hD hκ i j (mv i) (mG j) (iG j)
      simpa only [mul_comm] using P
    have hnI : Integrable (fun n : Coord q ↦ n) ν :=
      integrable_pi_iff.mpr (fun j ↦ (hν j).integrable (by norm_num))
    have hvI : Integrable (v i) ρ :=
      integrable_pi_iff.mpr (fun j ↦ (admissible_coordinate_memLp hv i j).integrable (by norm_num))
    have test (χ : Phase d q → ℝ) (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
        (ho : tsupport χ ⊆ Ω ×ˢ univ) :
        (∫ z, fderiv ℝ χ z (e,v i z) ∂ρ) = 0 := by
      have K := hv.2.2 i χ hχ hk ho
      simpa only [e,ρ,← map_add,Prod.mk_add_mk,add_zero,zero_add] using K
    have J := latentHeatShift_preserves_weak_form hnI hvI e test hb hbc hs hc hsrc
    change (∫ z, f z+fderiv ℝ ψ z (0,w i z) ∂θ) = 0
    rw [form]
    simpa only [f,T,V,latentPhaseMap,latentHeatShift,latentHeatVelocity,← map_add,
      Prod.mk_add_mk,add_zero,zero_add] using J

#print axioms kineticAction_eq_coordinate_integrals
#print axioms gaussianHeatedVelocity_admissible
end
end WassersteinHarmonicMapUniqueness
