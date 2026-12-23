import MathProofs.WassersteinHarmonicMapUniqueness

/-! Kinetic energy depends on the a.e. source kernel, not on values
chosen on null sets or outside the source. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem phaseMeasure_congr_kernel_ae {d q : ℕ}
    {Ω : Set (Coord d)} {κ η : Kernel (Coord d) (Coord q)}
    [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (h : κ =ᵐ[volume.restrict Ω] η) : phaseMeasure Ω κ = phaseMeasure Ω η :=
  Measure.compProd_congr h

theorem kineticAction_congr_phase {d q : ℕ} {Ω : Set (Coord d)}
    {κ η : Kernel (Coord d) (Coord q)}
    (h : phaseMeasure Ω κ = phaseMeasure Ω η)
    (v : Fin d → (Coord d × Coord q) → Coord q) : kineticAction Ω κ v = kineticAction Ω η v := by
  rw [kineticAction,kineticAction,h]

theorem admissibleVelocity_congr_phase {d q : ℕ} {Ω : Set (Coord d)}
    {κ η : Kernel (Coord d) (Coord q)}
    (h : phaseMeasure Ω κ = phaseMeasure Ω η)
    (v : Fin d → (Coord d × Coord q) → Coord q) : AdmissibleVelocity Ω κ v ↔ AdmissibleVelocity Ω η v := by
  rw [AdmissibleVelocity,AdmissibleVelocity,kineticAction_congr_phase h,h]

theorem dirichletEnergy_congr_kernel_ae {d q : ℕ} {Ω : Set (Coord d)}
    {κ η : Kernel (Coord d) (Coord q)} [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (h : κ =ᵐ[volume.restrict Ω] η) : dirichletEnergy Ω κ = dirichletEnergy Ω η := by
  have m := phaseMeasure_congr_kernel_ae h
  unfold dirichletEnergy
  apply le_antisymm
  · apply le_iInf
    intro v
    have hv := (admissibleVelocity_congr_phase m v.val).mpr v.property
    rw [← kineticAction_congr_phase m v.val]
    exact iInf_le (fun v : {v // AdmissibleVelocity Ω κ v} ↦ kineticAction Ω κ v.val) ⟨v.val,hv⟩
  · apply le_iInf
    intro v
    have hv := (admissibleVelocity_congr_phase m v.val).mp v.property
    rw [kineticAction_congr_phase m v.val]
    exact iInf_le (fun v : {v // AdmissibleVelocity Ω η v} ↦ kineticAction Ω η v.val) ⟨v.val,hv⟩

theorem kernel_supported_representative {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (κ : Kernel A Y) [IsMarkovKernel κ]
    {σ : Measure A} {S : Set Y} (mS : MeasurableSet S) {y₀ : Y} (h₀ : y₀ ∈ S)
    (hs : ∀ᵐ x ∂σ, κ x Sᶜ = 0) :
    ∃ η : Kernel A Y, IsMarkovKernel η ∧ η =ᵐ[σ] κ ∧ (∀ x, η x Sᶜ = 0) := by
  classical
  let A₀ := {x | κ x Sᶜ = 0}
  have mA : MeasurableSet A₀ :=
    (Kernel.measurable_coe κ mS.compl) (measurableSet_singleton (0:ℝ≥0∞))
  let η := Kernel.piecewise mA κ (Kernel.const A (Measure.dirac y₀))
  refine ⟨η,inferInstance,?_,?_⟩
  · filter_upwards [hs] with x hx
    rw [show η = Kernel.piecewise mA κ (Kernel.const A (Measure.dirac y₀)) from rfl,
      Kernel.piecewise_apply,if_pos (show x ∈ A₀ from hx)]
  · intro x
    change Kernel.piecewise mA κ (Kernel.const A (Measure.dirac y₀)) x Sᶜ = 0
    rw [Kernel.piecewise_apply]
    split_ifs with hx
    · exact hx
    · rw [Kernel.const_apply,Measure.dirac_apply' _ mS.compl]
      simp [h₀]

#print axioms phaseMeasure_congr_kernel_ae
#print axioms dirichletEnergy_congr_kernel_ae
#print axioms kernel_supported_representative
end
end WassersteinHarmonicMapUniqueness
