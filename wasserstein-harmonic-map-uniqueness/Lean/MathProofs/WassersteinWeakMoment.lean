import MathProofs.WassersteinKineticMinimum
import MathProofs.WassersteinPhaseFiberIntegrability
import MathProofs.WassersteinWeakDerivativeMollification

/-! The continuity equation tested against a separated, smooth weight.
This turns compact-target moments into genuine scalar weak derivatives. -/
open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem phase_moment_test {d q : ℕ} {Ω : Set (Coord d)}
    {κ : Kernel (Coord d) (Coord q)} {v : Fin d → Phase d q → Coord q}
    (hv : AdmissibleVelocity Ω κ v) (i : Fin d) {ψ : Coord d → ℝ} {f : Coord q → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (∫ p, f p.2 * fderiv ℝ ψ p.1 (Pi.single i 1) +
      ψ p.1 * fderiv ℝ f p.2 (v i p) ∂phaseMeasure Ω κ) = 0 := by
  let A (p : Phase d q) := ψ p.1 * f p.2
  have M : ContDiff ℝ ∞ A := (hψ.comp contDiff_fst).mul (hf.comp contDiff_snd)
  have P : tsupport A ⊆ tsupport ψ ×ˢ tsupport f := by
    apply closure_minimal _ ((isClosed_tsupport ψ).prod (isClosed_tsupport f))
    intro p hp
    change ψ p.1 * f p.2 ≠ 0 at hp
    exact ⟨subset_closure (left_ne_zero_of_mul hp),subset_closure (right_ne_zero_of_mul hp)⟩
  have K : HasCompactSupport A := (hc.isCompact.prod hfc.isCompact).of_isClosed_subset
    (isClosed_tsupport A) P
  have B (p : Phase d q) :
      fderiv ℝ A p (Pi.single i 1,v i p) =
        f p.2 * fderiv ℝ ψ p.1 (Pi.single i 1) + ψ p.1 * fderiv ℝ f p.2 (v i p) := by
    have H := (((hψ.differentiable (by simp) p.1).hasFDerivAt.comp p
      (hasFDerivAt_fst (𝕜:=ℝ))).mul (((hf.differentiable (by simp) p.2).hasFDerivAt.comp p
      (hasFDerivAt_snd (𝕜:=ℝ)))))
    change fderiv ℝ ((ψ ∘ Prod.fst) * (f ∘ Prod.snd)) p (_,_) = _
    rw [H.fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul,comp_apply]
    change ψ p.1 * fderiv ℝ f p.2 (v i p) +
      f p.2 * fderiv ℝ ψ p.1 (Pi.single i 1) = _
    ring
  have W := hv.2.2 i A M K (P.trans (Set.prod_mono hs (subset_univ _)))
  simp_rw [← B]
  simpa only [← map_add,Prod.mk_add_mk,add_zero,zero_add] using W

theorem weak_moment_of_phase {d q : ℕ} {Ω : Set (Coord d)} (_hΩ : MeasurableSet Ω)
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] {v : Fin d → Phase d q → Coord q}
    (hv : AdmissibleVelocity Ω κ v) (i : Fin d) {f : Coord q → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (iF : Integrable (fun p : Phase d q ↦ f p.2) (phaseMeasure Ω κ))
    (iV : Integrable (fun p : Phase d q ↦ fderiv ℝ f p.2 (v i p)) (phaseMeasure Ω κ)) :
    weakDirectionalDerivative volume Ω (Pi.single i 1)
      (fun x ↦ ∫ y,f y ∂κ x) (fun x ↦ ∫ y,fderiv ℝ f y (v i (x,y)) ∂κ x) := by
  intro ψ hψ hc hs
  let dψ (x : Coord d) := fderiv ℝ ψ x (Pi.single i 1)
  have C : Continuous dψ := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have D : HasCompactSupport dψ :=
    (hc.fderiv ℝ).comp_left (g:=fun A : Coord d →L[ℝ] ℝ ↦ A (Pi.single i 1)) (by simp)
  have bdd {g : Coord d → ℝ} (c : Continuous g) (H : HasCompactSupport g) :
      ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C := by
    obtain ⟨B,hB⟩ := H.isCompact.bddAbove_image c.norm.continuousOn
    exact ⟨max B 0,fun x ↦ by
      by_cases hx : x∈tsupport g
      · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]; exact le_max_right _ _⟩
  obtain ⟨C1,hC1⟩ := bdd C D
  obtain ⟨C2,hC2⟩ := bdd hψ.continuous hc
  have iψ : Integrable (fun p : Phase d q ↦ f p.2 * dψ p.1) (phaseMeasure Ω κ) := by
    simpa only [mul_comm] using iF.bdd_mul (C.comp continuous_fst).aestronglyMeasurable
      ⟨C1,fun p : Phase d q ↦ hC1 p.1⟩
  have iφ : Integrable (fun p : Phase d q ↦ ψ p.1 * fderiv ℝ f p.2 (v i p)) (phaseMeasure Ω κ) :=
    iV.bdd_mul (hψ.continuous.comp continuous_fst).aestronglyMeasurable ⟨C2,fun p : Phase d q ↦ hC2 p.1⟩
  have W := phase_moment_test hv i hψ hc hs hf hfc
  change (∫ p, f p.2 * dψ p.1 + ψ p.1 * fderiv ℝ f p.2 (v i p) ∂phaseMeasure Ω κ) = 0 at W
  rw [integral_add iψ iφ] at W
  unfold phaseMeasure at W
  rw [Measure.integral_compProd iψ, Measure.integral_compProd iφ] at W
  simp_rw [integral_mul_const,integral_const_mul] at W
  have F (x : Coord d) (hx : x∉Ω) : dψ x = 0 :=
    by simp [dψ,fderiv_of_notMem_tsupport ℝ (fun z ↦ hx (hs z))]
  have G (x : Coord d) (hx : x∉Ω) : ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun z ↦ hx (hs z))
  have Ea := setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ω) (μ:=volume)
    (f:=fun x ↦ (∫ y,f y ∂κ x)*dψ x) (fun x hx ↦ by simp [F x hx])
  have Eb := setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ω) (μ:=volume)
    (f:=fun x ↦ ψ x*(∫ y,fderiv ℝ f y (v i (x,y)) ∂κ x)) (fun x hx ↦ by simp [G x hx])
  rw [Ea,Eb] at W
  change (∫ y, (∫ z,f z ∂κ y)*dψ y) = -_
  rw [show (fun y ↦ (∫ z,fderiv ℝ f z (v i (y,z)) ∂κ y)*ψ y) =
    (fun y ↦ ψ y*(∫ z,fderiv ℝ f z (v i (y,z)) ∂κ y)) from funext fun _ ↦ mul_comm _ _]
  linarith only [W]

#print axioms phase_moment_test
#print axioms weak_moment_of_phase
end
end WassersteinHarmonicMapUniqueness
