import MathProofs.WassersteinWeakMoment
import MathProofs.WassersteinGaussianWeakDensity
import MathProofs.WassersteinLabelCovariance

/-! The coordinate square moment of an arbitrary compactly supported
kinetic competitor has the exact expected flux. -/
open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ContDiff Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem scalar_square_moment_weak {d q : ℕ} {Ω : Set (Coord d)} (hΩ : MeasurableSet Ω)
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
    [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {D : Set (Coord q)} (hD : IsCompact D) (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    (i : Fin d) (j : Fin q) :
    weakDirectionalDerivative volume Ω (Pi.single i 1)
      (fun x ↦ ∫ y,(y j)^2 ∂κ x)
      (fun x ↦ ∫ y,2*y j*v i (x,y) j ∂κ x) := by
  obtain ⟨η,hη,hηC,hη1⟩ := compact_target_cutoff_one hD
  let f (y : Coord q) := η y*(y j)^2
  have fs : ContDiff ℝ ∞ f := hη.mul ((contDiff_apply ℝ ℝ j).pow 2)
  have fc : HasCompactSupport f := hηC.mul_right
  have qx (y : Coord q) (hy : y∈D) : f y = (y j)^2 := by
    simp only [f,(hη1 y hy).eq_of_nhds,one_mul]
  have qd (y : Coord q) (hy : y∈D) (u : Coord q) :
      fderiv ℝ f y u = 2*y j*u j := by
    have E : f =ᶠ[𝓝 y] fun z ↦ (z j)^2 :=
      (hη1 y hy).mono fun z hz ↦ by simp only [f,hz,one_mul]
    rw [E.fderiv_eq]
    have t := (hasFDerivAt_apply (𝕜:=ℝ) j y).pow 2
    rw [t.fderiv]
    simp [smul_eq_mul]
  have hφ : ∀ᵐ p ∂phaseMeasure Ω κ, p.2∈D := by
    apply Measure.ae_compProd_of_ae_ae (hD.isClosed.measurableSet.preimage measurable_snd)
    exact hκ.mono fun x hx ↦ ae_iff.mpr hx
  obtain ⟨B,b⟩ := hD.bddAbove_image (continuous_apply j).abs.continuousOn
  let R := max B 0
  have r0 : 0 ≤ R := le_max_right _ _
  have rB (y : Coord q) (hy : y∈D) : |y j| ≤ R :=
    (b (mem_image_of_mem _ hy)).trans (le_max_left _ _)
  have iF : Integrable (fun p : Phase d q ↦ f p.2) (phaseMeasure Ω κ) := by
    apply (integrable_const (R^2)).mono' (fs.continuous.comp continuous_snd).aestronglyMeasurable
    filter_upwards [hφ] with p hp
    change ‖f p.2‖ ≤ R^2
    rw [Real.norm_eq_abs,qx _ hp,abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) r0).mpr (rB p.2 hp)
  have iv := (admissible_coordinate_memLp hv i j).integrable (by norm_num)
  have iN : Integrable (fun p : Phase d q ↦ 2*p.2 j*v i p j) (phaseMeasure Ω κ) := by
    have (p : Phase d q) : ‖2*p.2 j*v i p j‖ = (2*|p.2 j|)*|v i p j| := by
      rw [Real.norm_eq_abs, abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    refine ((iv.norm).const_mul (2*R)).mono'
      ((((measurable_pi_apply j).comp measurable_snd).const_mul (2:ℝ)).aemeasurable.mul
      ((measurable_pi_apply j).comp_aemeasurable (hv.1 i).aemeasurable)).aestronglyMeasurable ?_
    filter_upwards [hφ] with p hp
    change ‖2*p.2 j*v i p j‖ ≤ (2*R)*‖v i p j‖
    rw [this p,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rB p.2 hp) (by norm_num)) (abs_nonneg _)
  have iV : Integrable (fun p : Phase d q ↦ fderiv ℝ f p.2 (v i p)) (phaseMeasure Ω κ) :=
    iN.congr (hφ.mono fun p hp ↦ (qd p.2 hp (v i p)).symm)
  have w := weak_moment_of_phase hΩ hv i fs fc iF iV
  have ae : ∀ᵐ x ∂volume, x∈Ω → ∀ᵐ y ∂κ x, y∈D :=
    (ae_restrict_iff' hΩ).mp (hκ.mono fun _ h ↦ ae_iff.mpr h)
  intro ψ hψ hc hs
  have E := w ψ hψ hc hs
  have F : (fun x ↦ (∫ y,(y j)^2 ∂κ x)*fderiv ℝ ψ x (Pi.single i 1)) =ᵐ[volume]
      (fun x ↦ (∫ y,f y ∂κ x)*fderiv ℝ ψ x (Pi.single i 1)) := by
    filter_upwards [ae] with x hx
    by_cases h : x∈Ω
    · rw [integral_congr_ae ((hx h).mono fun y hy ↦ (qx y hy).symm)]
    · rw [fderiv_of_notMem_tsupport ℝ (fun z ↦ h (hs z)),zero_apply,mul_zero,mul_zero]
  have G : (fun x ↦ (∫ y,2*y j*v i (x,y) j ∂κ x)*ψ x) =ᵐ[volume]
      (fun x ↦ (∫ y,fderiv ℝ f y (v i (x,y)) ∂κ x)*ψ x) := by
    filter_upwards [ae] with x hx
    by_cases h : x∈Ω
    · rw [integral_congr_ae ((hx h).mono fun y hy ↦ (qd y hy _).symm)]
    · rw [image_eq_zero_of_notMem_tsupport (fun z ↦ h (hs z)),mul_zero,mul_zero]
  rwa [integral_congr_ae F,integral_congr_ae G]

theorem square_moment_flux_sq_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x,u x*v x ∂μ)^2 ≤ (∫ x,u x^2 ∂μ)*(∫ x,v x^2 ∂μ) :=
  integral_cauchy_schwarz_sq_real hu hv

#print axioms scalar_square_moment_weak
#print axioms square_moment_flux_sq_bound
end
end WassersteinHarmonicMapUniqueness
