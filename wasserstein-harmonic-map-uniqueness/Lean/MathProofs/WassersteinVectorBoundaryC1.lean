import MathProofs.WassersteinPhaseBoundaryC1

/-! For bounded measurable sources and compact targets, equality in the
ambient smooth scalar convention is precisely equality on all ambient
C¹ vector tests. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 850000
variable {d q : ℕ} {U : Set (Coord d)} {K : Set (Coord q)}
local notation "P" => Phase d q
local notation "X" => Coord d
local notation "Y" => Coord q

theorem phase_ae_mem_compact_product {κ : Kernel X Y} [IsMarkovKernel κ]
    (mU : MeasurableSet U) (bU : Bornology.IsBounded U) (cK : IsCompact K)
    (hκ : ∀ᵐ x ∂(volume.restrict U), κ x Kᶜ = 0) :
    IsCompact (closure U ×ˢ K) ∧
      ∀ᵐ p ∂phaseMeasure U κ, p ∈ closure U ×ˢ K := by
  refine ⟨bU.isCompact_closure.prod cK,?_⟩
  apply Measure.ae_compProd_of_ae_ae (isClosed_closure.measurableSet.prod cK.measurableSet)
  filter_upwards [ae_restrict_mem mU,hκ] with x hx hxs
  have ys : ∀ᵐ y ∂κ x, y ∈ K := ae_iff.mpr hxs
  exact ys.mono (fun y hy ↦ ⟨subset_closure hx,hy⟩)

/-- Summation of the continuity-equation boundary terms in each source
direction, tested against the corresponding vector component. -/
def phaseVectorBoundaryFunctional (U : Set X) (κ : Kernel X Y)
    (v : Fin d → P → Y) (A : P → X) : ℝ :=
  ∑ i, phaseBoundaryFunctional U κ v i (fun p ↦ A p i)

theorem phaseVectorBoundaryFunctional_eq_integral {κ : Kernel X Y}
    [IsMarkovKernel κ] {v : Fin d → P → Y} (hv : AdmissibleVelocity U κ v)
    (hU : volume U < ⊤) {L : Set P} (hL : IsCompact L)
    (hκ : ∀ᵐ p ∂phaseMeasure U κ, p ∈ L) {A : P → X} (as : ContDiff ℝ 1 A) :
    phaseVectorBoundaryFunctional U κ v A =
      ∫ p, ∑ i, fderiv ℝ (fun z ↦ A z i) p (Pi.single i 1,v i p) ∂phaseMeasure U κ := by
  unfold phaseVectorBoundaryFunctional phaseBoundaryFunctional
  exact (integral_finset_sum _ (fun i _ ↦
    phase_boundary_c1_integrable_of_phase_compact hU hv hL hκ i
      ((contDiff_apply ℝ ℝ i).comp as))).symm

theorem phase_sameBoundaryFunctional_iff_vector_c1_of_phase_compact {κ η : Kernel X Y}
    [IsMarkovKernel κ] [IsMarkovKernel η] {v w : Fin d → P → Y}
    (hv : AdmissibleVelocity U κ v) (hw : AdmissibleVelocity U η w)
    (hU : volume U < ⊤) {L : Set P} (hL : IsCompact L)
    (hκ : ∀ᵐ p ∂phaseMeasure U κ, p ∈ L)
    (hη : ∀ᵐ p ∂phaseMeasure U η, p ∈ L) :
    PhaseSameBoundaryFunctional U κ η v w ↔
      ∀ A : P → X, ContDiff ℝ 1 A →
        phaseVectorBoundaryFunctional U κ v A = phaseVectorBoundaryFunctional U η w A := by
  constructor
  · intro h A as
    unfold phaseVectorBoundaryFunctional
    apply Finset.sum_congr rfl
    intro i _
    exact phase_sameBoundaryFunctional_c1_of_phase_compact hU
      hv hw h hL hκ hη i ((contDiff_apply ℝ ℝ i).comp as)
  · intro h j A as ac
    let B (p : P) : X := Pi.single j (A p)
    have bs : ContDiff ℝ 1 B := by
      apply contDiff_pi.mpr
      intro i
      by_cases e : i = j
      · subst i
        simpa only [B,Pi.single_eq_same] using (as.of_le (by simp) : ContDiff ℝ 1 A)
      · simpa only [B,Pi.single_eq_of_ne e] using
          (contDiff_const : ContDiff ℝ 1 (fun _ : P ↦ (0:ℝ)))
    have J := h B bs
    have zero (k : Kernel X Y) (u : Fin d → P → Y) (i : Fin d) :
        phaseBoundaryFunctional U k u i (fun _ ↦ 0) = 0 := by
      simp [phaseBoundaryFunctional]
    have eval (k : Kernel X Y) (u : Fin d → P → Y) :
        phaseVectorBoundaryFunctional U k u B = phaseBoundaryFunctional U k u j A := by
      unfold phaseVectorBoundaryFunctional
      rw [Finset.sum_eq_single j]
      · simp only [B,Pi.single_eq_same]
      · intro i _ e
        simpa only [B,Pi.single_eq_of_ne e] using zero k u i
      · simp
    simpa only [eval] using J

theorem phase_sameBoundaryFunctional_iff_vector_c1 {κ η : Kernel X Y}
    [IsMarkovKernel κ] [IsMarkovKernel η] {v w : Fin d → P → Y}
    (hv : AdmissibleVelocity U κ v) (hw : AdmissibleVelocity U η w)
    (mU : MeasurableSet U) (bU : Bornology.IsBounded U) (cK : IsCompact K)
    (hκ : ∀ᵐ x ∂(volume.restrict U), κ x Kᶜ = 0)
    (hη : ∀ᵐ x ∂(volume.restrict U), η x Kᶜ = 0) :
    PhaseSameBoundaryFunctional U κ η v w ↔
      ∀ A : P → X, ContDiff ℝ 1 A →
        phaseVectorBoundaryFunctional U κ v A = phaseVectorBoundaryFunctional U η w A := by
  have L := phase_ae_mem_compact_product mU bU cK hκ
  have R := phase_ae_mem_compact_product mU bU cK hη
  exact phase_sameBoundaryFunctional_iff_vector_c1_of_phase_compact hv hw
    (bU.measure_lt_top (μ := volume)) L.1 L.2 R.2

#print axioms phase_ae_mem_compact_product
#print axioms phaseVectorBoundaryFunctional_eq_integral
#print axioms phase_sameBoundaryFunctional_iff_vector_c1_of_phase_compact
#print axioms phase_sameBoundaryFunctional_iff_vector_c1
end
end WassersteinHarmonicMapUniqueness
