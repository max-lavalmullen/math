import MathProofs.WassersteinAdmissibleC1
import MathProofs.WassersteinVectorBoundaryC1

/-! Compare the formal phase action with the usual vector C¹ testing
convention. Together with the kinetic density form of the action, this
removes any extra smoothness of tests from the mathematical statement. -/
open Set MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}
local notation "X" => Coord d
local notation "Y" => Coord q
local notation "P" => Phase d q

set_option maxHeartbeats 1800000 in
theorem admissibleVelocity_iff_vector_C1 {Ω : Set X} (oΩ : IsOpen Ω)
    (hΩ : volume Ω < ⊤) {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin d → P → Y}
    [IsFiniteMeasure (phaseMeasure Ω κ)] :
    AdmissibleVelocity Ω κ v ↔
    (∀ i, AEStronglyMeasurable (v i) (phaseMeasure Ω κ)) ∧ kineticAction Ω κ v < ⊤ ∧
    ∀ A : P → X, ContDiff ℝ 1 A → HasCompactSupport A → tsupport A ⊆ Ω ×ˢ univ →
      phaseVectorBoundaryFunctional Ω κ v A = 0 := by
  constructor
  · intro hv
    refine ⟨hv.1,hv.2.1,?_⟩
    intro A As Ac AΩ
    unfold phaseVectorBoundaryFunctional
    apply Finset.sum_eq_zero
    intro i _
    let ψ (z : P) := A z i
    have f1 : ContDiff ℝ 1 ψ := (contDiff_apply ℝ ℝ i).comp As
    have sub : tsupport ψ ⊆ tsupport A := by
      apply closure_mono
      intro z hz
      exact fun h => hz (by simp [ψ,show A z = 0 from h])
    have fc : HasCompactSupport ψ := Ac.isCompact.of_isClosed_subset (isClosed_tsupport _) sub
    have h := admissibleVelocity_weak_C1 oΩ hv i f1 fc (sub.trans AΩ)
    unfold phaseBoundaryFunctional
    simpa only [← map_add,Prod.mk_add_mk,add_zero,zero_add] using h
  · rintro ⟨mv,kv,h⟩
    refine ⟨mv,kv,?_⟩
    intro i ψ ps pc Ωp
    let A (z : P) : X := Pi.single i (ψ z)
    have As : ContDiff ℝ 1 A := by
      apply contDiff_pi.mpr
      intro j
      by_cases e : j = i
      · subst j
        simpa only [A,Pi.single_eq_same] using (ps.of_le (by simp) : ContDiff ℝ 1 ψ)
      · simpa only [A,Pi.single_eq_of_ne e] using
          (contDiff_const : ContDiff ℝ 1 (fun _ : P => (0:ℝ)))
    have sub : tsupport A ⊆ tsupport ψ := by
      apply closure_mono
      intro z hz
      exact fun e => hz (by simp [A,show ψ z = 0 from e])
    have Ac : HasCompactSupport A := pc.isCompact.of_isClosed_subset (isClosed_tsupport _) sub
    have b := h A As Ac (sub.trans Ωp)
    unfold phaseVectorBoundaryFunctional at b
    rw [Finset.sum_eq_single i] at b
    · simp only [A,Pi.single_eq_same] at b
      unfold phaseBoundaryFunctional at b
      simpa only [← map_add,Prod.mk_add_mk,add_zero,zero_add] using b
    · intro j _ ne
      simp [A,Pi.single_eq_of_ne ne,phaseBoundaryFunctional]
    · simp

#print axioms admissibleVelocity_iff_vector_C1
end
end WassersteinHarmonicMapUniqueness
