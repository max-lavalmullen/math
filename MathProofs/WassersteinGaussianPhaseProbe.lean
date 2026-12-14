import MathProofs.WassersteinGaussianDirectionalJet
import MathProofs.WassersteinKineticMinimum

/-! Test the actual unsmoothed weak continuity equation with a positive-time
Gaussian probe and a compact latent cutoff that equals one on the old target.
The source-time derivative and latent derivative appear with their exact signs. -/
open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped NNReal ENNReal BigOperators ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianPhaseProbe_weak {d q : ℕ} {Ω : Set (Coord d)}
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {D : Set (Coord q)} (hD : MeasurableSet D)
    (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    {τ ψ : Coord d → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hψ : ContDiff ℝ ∞ ψ) (hψC : HasCompactSupport ψ) (hψS : tsupport ψ ⊆ Ω)
    (hpos : ∀ x ∈ tsupport ψ, 0 < τ x)
    {η : Coord q → ℝ} (hη : ContDiff ℝ ∞ η) (hηC : HasCompactSupport η)
    (hη1 : ∀ y ∈ D, η =ᶠ[𝓝 y] fun _ ↦ 1)
    (i : Fin d) (z : Coord q) :
    (∫ p, gaussianRealHeatKernel (τ p.1) p.2 z *
      ((fderiv ℝ ψ p.1) (Pi.single i 1) +
        ψ p.1 * (((fderiv ℝ τ p.1) (Pi.single i 1)) *
            gaussianKernelTimeFactor (τ p.1) p.2 z +
          gaussianKernelLatentFactor (τ p.1) p.2 z (v i p))) ∂phaseMeasure Ω κ) = 0 := by
  let G (r : ℝ × Coord q) := gaussianRealHeatKernel r.1 r.2 z
  let A (p : Phase d q) : ℝ × Coord q := (τ p.1,p.2)
  let Φ (p : Phase d q) := ψ p.1 * (G (A p) * η p.2)
  let e : Coord d := Pi.single i 1
  have Ac : ContDiff ℝ ∞ A := (hτ.comp contDiff_fst).prodMk contDiff_snd
  have φC : ContDiff ℝ ∞ Φ := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hx : p.1 ∈ tsupport ψ
    · have hg : ContDiffAt ℝ ∞ G (A p) := gaussianKernel_contDiffAt_pos (hpos _ hx) z
      exact ((hψ.comp contDiff_fst).contDiffAt).mul
        ((hg.comp p Ac.contDiffAt).mul ((hη.comp contDiff_snd).contDiffAt))
    · have Q : Φ =ᶠ[𝓝 p] fun _ ↦ 0 := by
        have H : ∀ᶠ r in 𝓝 p, r.1 ∉ tsupport ψ :=
          continuous_fst.continuousAt.preimage_mem_nhds
            ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hx)
        exact H.mono fun r hr ↦ by simp [Φ,image_eq_zero_of_notMem_tsupport hr]
      exact contDiffAt_const.congr_of_eventuallyEq Q
  have φS : tsupport Φ ⊆ tsupport ψ ×ˢ tsupport η := by
    apply closure_minimal _ ((isClosed_tsupport ψ).prod (isClosed_tsupport η))
    intro p hp
    change ψ p.1 * (G (A p) * η p.2) ≠ 0 at hp
    exact ⟨subset_closure (left_ne_zero_of_mul hp),
      subset_closure (right_ne_zero_of_mul (right_ne_zero_of_mul hp))⟩
  have φK : HasCompactSupport Φ := (hψC.isCompact.prod hηC.isCompact).of_isClosed_subset
    (isClosed_tsupport Φ) φS
  have hT := hv.2.2 i Φ φC φK (φS.trans (Set.prod_mono hψS (subset_univ _)))
  have hd : ∀ᵐ p ∂phaseMeasure Ω κ, p.2 ∈ D := by
    apply Measure.ae_compProd_of_ae_ae (hD.preimage measurable_snd)
    filter_upwards [hκ] with x hx
    exact ae_iff.mpr hx
  suffices ID : (fun p : Phase d q ↦ (fderiv ℝ Φ p) (e,v i p)) =ᵐ[phaseMeasure Ω κ]
      fun p ↦ G (A p) * ((fderiv ℝ ψ p.1) e +
        ψ p.1 * ((fderiv ℝ τ p.1) e * gaussianKernelTimeFactor (τ p.1) p.2 z +
          gaussianKernelLatentFactor (τ p.1) p.2 z (v i p))) by
    rw [← integral_congr_ae ID]
    simpa only [e,← map_add,Prod.mk_add_mk,add_zero,zero_add] using hT
  filter_upwards [hd] with p hp
  by_cases hx : p.1 ∈ tsupport ψ
  · have P : η ∘ (Prod.snd : Phase d q → Coord q) =ᶠ[𝓝 p] fun _ ↦ 1 :=
      (hη1 p.2 hp).comp_tendsto continuous_snd.continuousAt
    have EF : Φ =ᶠ[𝓝 p] fun w ↦ ψ w.1 * G (A w) :=
      P.mono fun w hw ↦ by
        change η w.2 = 1 at hw
        simp [Φ,hw]
    rw [EF.fderiv_eq]
    have Gd : DifferentiableAt ℝ G (A p) :=
      (gaussianKernel_contDiffAt_pos (hpos _ hx) z).differentiableAt (by simp)
    have DA : HasFDerivAt A
        (((fderiv ℝ τ p.1).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)) p :=
      ((hτ.differentiable (by simp) p.1).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜:=ℝ))).prodMk
        (hasFDerivAt_snd (𝕜:=ℝ))
    have DP := ((hψ.differentiable (by simp) p.1).hasFDerivAt.comp p
      (hasFDerivAt_fst (𝕜:=ℝ))).mul (Gd.hasFDerivAt.comp p DA)
    change (fderiv ℝ (((ψ ∘ Prod.fst : Phase d q → ℝ)) * (G ∘ A)) p) (e,v i p) = _
    rw [DP.fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul,comp_apply,prod_apply]
    change ψ p.1 * (fderiv ℝ G (A p)) ((fderiv ℝ τ p.1) e,v i p) +
      G (A p) * (fderiv ℝ ψ p.1) e = _
    rw [show fderiv ℝ G (A p) ((fderiv ℝ τ p.1) e,v i p) =
      G (A p)*((fderiv ℝ τ p.1) e*gaussianKernelTimeFactor (τ p.1) p.2 z +
        gaussianKernelLatentFactor (τ p.1) p.2 z (v i p)) from
      gaussianKernel_directionalAt (hpos _ hx) p.2 z (v i p) ((fderiv ℝ τ p.1) e)]
    ring
  · have P : p ∉ tsupport Φ := fun hp ↦ hx (φS hp).1
    have e₀ : ψ p.1 = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [fderiv_of_notMem_tsupport ℝ P,fderiv_of_notMem_tsupport ℝ hx,e₀]
    simp

#print axioms gaussianPhaseProbe_weak
end
end WassersteinHarmonicMapUniqueness
