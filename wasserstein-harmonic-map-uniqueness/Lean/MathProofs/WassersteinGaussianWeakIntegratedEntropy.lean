import MathProofs.WassersteinGaussianEntropyFiberBridge

/-! Integrating the genuine weak entropy-density derivative over the whole
ambient target on a positive-time source slice. Joint L¹ follows from
the Gaussian majorants, not from a blanket assumption of bounded density. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ContDiff ENNReal NNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianSourceEntropy_weakDerivative_of_measurable_pair {d q : ℕ}
    {Ω U : Set (Coord d)} (hΩ : MeasurableSet Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hK : IsCompact (closure U))
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {D : Set (Coord q)} (hD : IsCompact D)
    (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    {τ : Coord d → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 ≤ R)
    (hτa : ∀ x ∈ closure U, a ≤ τ x) (hτb : ∀ x ∈ closure U, τ x ≤ b)
    (hDsq : ∀ y ∈ D, heatNormSq y ≤ R) (i : Fin d) :
    let B (x : Coord d) (z : Coord q) := U.indicator
      (fun x ↦ let r := gaussianSourceDensity τ κ x z; r*Real.log r) x
    let B' (x : Coord d) (z : Coord q) := U.indicator
      (fun x ↦ (1+Real.log (gaussianSourceDensity τ κ x z))*gaussianSourceDensityDeriv τ κ v i x z) x
    AEStronglyMeasurable (Function.uncurry B) ((volume : Measure (Coord d)).prod (volume : Measure (Coord q))) →
    AEStronglyMeasurable (Function.uncurry B') ((volume : Measure (Coord d)).prod (volume : Measure (Coord q))) →
    weakDirectionalDerivative volume U (Pi.single i 1)
      (fun x ↦ ∫ z, B x z) (fun x ↦ ∫ z, B' x z) := by
  intro B B' mB mB'
  let ν := phaseMeasure Ω κ
  let F (p : Phase d q) := 1+∑ j, |v i p j|
  let W := U.indicator (fun x ↦ ∫ y, F (x,y) ∂κ x)
  have hvI (j : Fin q) : Integrable (fun p ↦ v i p j) ν :=
    (admissible_coordinate_memLp hv i j).integrable (by norm_num)
  have iF : Integrable F ν :=
    (integrable_const 1).add (integrable_finset_sum Finset.univ fun j _ ↦ (hvI j).abs)
  have iW : Integrable W volume := indicator_integral_fiber_integrable hΩ hUΩ (F:=F)
    (by
      convert iF.indicator (hU.measurableSet.preimage measurable_fst) using 1)
  let e : Coord d := Pi.single i 1
  have cT : Continuous (fun x ↦ fderiv ℝ τ x e) :=
    (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hτ.continuous_fderiv (by simp))
  obtain ⟨T₀,hT₀⟩ := hK.bddAbove_image cT.norm.continuousOn
  let T := max T₀ 0
  have hT : 0 ≤ T := le_max_right _ _
  obtain ⟨P,iP,hP,PB⟩ := gaussianSourceEntropyDensity_fiber_envelope (d:=d) (q:=q) ha hab hR hT
  obtain ⟨Q,iQ,QB⟩ := gaussian_heat_slice_entropy_envelope (q:=q) ha hab hR
  have xh (j : Fin q) : ∀ᵐ x ∂volume.restrict Ω, Integrable (fun y ↦ v i (x,y) j) (κ x) :=
    ((Measure.integrable_compProd_iff (hvI j).aestronglyMeasurable).mp (hvI j)).1
  have xiv : ∀ᵐ x ∂volume.restrict Ω, ∀ j : Fin q, Integrable (fun y ↦ v i (x,y) j) (κ x) :=
    ae_all_iff.mpr xh
  have Uiv : ∀ᵐ x ∂volume, x ∈ Ω → ∀ j : Fin q, Integrable (fun y ↦ v i (x,y) j) (κ x) :=
    (ae_restrict_iff' hΩ).mp xiv
  have Uκ : ∀ᵐ x ∂volume, x ∈ Ω → κ x Dᶜ = 0 := (ae_restrict_iff' hΩ).mp hκ
  have hFst : QuasiMeasurePreserving (Prod.fst : Coord d × Coord q → Coord d)
      ((volume : Measure (Coord d)).prod (volume : Measure (Coord q))) volume :=
    quasiMeasurePreserving_fst
  have iB' : Integrable (Function.uncurry B') ((volume : Measure (Coord d)).prod (volume : Measure (Coord q))) := by
    apply (iW.mul_prod iP).mono' mB'
    filter_upwards [hFst.ae Uiv,hFst.ae Uκ] with p hvp hkp
    by_cases h : p.1 ∈ U
    · have hx := hUΩ h
      have hu : ∀ᵐ y ∂κ p.1, heatNormSq y ≤ R := (ae_iff.mpr (hkp hx)).mono hDsq
      have HT : |fderiv ℝ τ p.1 (Pi.single i 1)| ≤ T :=
        (hT₀ (mem_image_of_mem _ (subset_closure h))).trans (le_max_left _ _)
      have H := PB i p.1 (hτa _ (subset_closure h)) (hτb _ (subset_closure h)) HT hu (hvp hx) p.2
      change ‖B' p.1 p.2‖ ≤ W p.1*P p.2
      simpa only [B',W,indicator_of_mem h,Real.norm_eq_abs,F,mul_comm] using H
    · simp [Function.uncurry,B',W,h]
  have IF : Integrable (U.indicator (fun _ : Coord d ↦ (1:ℝ))) volume := by
    apply (integrable_indicator_iff hU.measurableSet).mpr
    exact integrableOn_const ((measure_mono subset_closure).trans_lt hK.measure_lt_top).ne
  have iB : Integrable (Function.uncurry B) ((volume : Measure (Coord d)).prod (volume : Measure (Coord q))) := by
    apply (IF.mul_prod iQ).mono' mB
    filter_upwards [hFst.ae Uκ] with p hkp
    by_cases h : p.1 ∈ U
    · have t0 : 0 < τ p.1 := ha.trans_le (hτa _ (subset_closure h))
      let s := Real.toNNReal (τ p.1)
      have eqs : (s:ℝ) = τ p.1 := Real.coe_toNNReal _ t0.le
      have hu : ∀ᵐ y ∂κ p.1, heatNormSq y ≤ R := (ae_iff.mpr (hkp (hUΩ h))).mono hDsq
      have L := QB s (by rw [eqs]; exact hτa _ (subset_closure h))
        (by rw [eqs]; exact hτb _ (subset_closure h)) (κ p.1) hu p.2
      rw [← gaussianSourceDensity_agrees p.1 p.2 t0.le] at L
      change ‖B p.1 p.2‖ ≤ U.indicator (fun _ ↦ (1:ℝ)) p.1*Q p.2
      simpa only [B,indicator_of_mem h,one_mul,Real.norm_eq_abs] using L
    · simp [Function.uncurry,B,h]
  exact weakDirectionalDerivative_integrate_joint_L1 e B B'
    (Eventually.of_forall fun z ↦ gaussianSourceEntropyDensity_weakDerivative hΩ hU hUΩ hK
      hv hD hκ hτ ha hab hτa hτb hDsq i z) iB iB'

#print axioms gaussianSourceEntropy_weakDerivative_of_measurable_pair
end
end WassersteinHarmonicMapUniqueness
