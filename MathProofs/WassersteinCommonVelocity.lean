import MathProofs.WassersteinMixtureAction

/-! Equality at the original kinetic minimum gives an actual common velocity,
not just equality of actions or a weak limiting velocity. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}

theorem admissibleVelocity_congr {Ω : Set (Coord d)} {μ : Kernel (Coord d) (Coord q)}
    {v w : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω μ v)
    (he : ∀ᵐ z ∂phaseMeasure Ω μ, ∀ i, v i z = w i z) :
    AdmissibleVelocity Ω μ w := by
  refine ⟨fun i ↦ (hv.1 i).congr (he.mono fun z hz ↦ hz i), ?_, ?_⟩
  · rw [← kineticAction_congr_fields he]; exact hv.2.1
  · intro i ψ hψ hc hsrc
    rw [← hv.2.2 i ψ hψ hc hsrc]
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz i]

theorem commonVelocity_of_equalKernel_minimum {Ω : Set (Coord d)}
    {μ ν : Kernel (Coord d) (Coord q)} [IsMarkovKernel μ] [IsMarkovKernel ν]
    (hΩ : volume Ω < ⊤)
    (hfin : dirichletEnergy Ω μ < ⊤)
    (hEq : dirichletEnergy Ω μ = dirichletEnergy Ω ν)
    (hmin : dirichletEnergy Ω μ ≤ dirichletEnergy Ω (equalKernel μ ν)) :
    ∃ V : Fin d → Phase d q → Coord q, (∀ i, Measurable (V i)) ∧
      AdmissibleVelocity Ω (equalKernel μ ν) V ∧ AdmissibleVelocity Ω μ V ∧
      AdmissibleVelocity Ω ν V ∧
      kineticAction Ω (equalKernel μ ν) V = dirichletEnergy Ω μ ∧
      kineticAction Ω μ V = dirichletEnergy Ω μ ∧
      kineticAction Ω ν V = dirichletEnergy Ω ν := by
  haveI := phaseFinite Ω μ hΩ
  haveI := phaseFinite Ω ν hΩ
  obtain ⟨u,hu,huE,_⟩ := kineticAction_has_minimizer (μ := μ) hfin
  obtain ⟨w,hw,hwE,_⟩ := kineticAction_has_minimizer (μ := ν) (hEq ▸ hfin)
  let v₁ (i : Fin d) := (hu.1 i).mk (u i)
  let v₂ (i : Fin d) := (hw.1 i).mk (w i)
  have h1 : ∀ᵐ z ∂phaseMeasure Ω μ, ∀ i, u i z = v₁ i z :=
    eventually_all.mpr (fun i ↦ (hu.1 i).ae_eq_mk)
  have h2 : ∀ᵐ z ∂phaseMeasure Ω ν, ∀ i, w i z = v₂ i z :=
    eventually_all.mpr (fun i ↦ (hw.1 i).ae_eq_mk)
  have h₁ := admissibleVelocity_congr hu h1
  have h₂ := admissibleVelocity_congr hw h2
  have hm₁ (i : Fin d) : Measurable (v₁ i) := (hu.1 i).measurable_mk
  have hm₂ (i : Fin d) : Measurable (v₂ i) := (hw.1 i).measurable_mk
  have hs₁ (i : Fin d) (j : Fin q) := (memLp_two_iff_integrable_sq
    ((measurable_pi_apply j).comp (hm₁ i)).aestronglyMeasurable).mp
      (admissible_coordinate_memLp h₁ i j)
  have hs₂ (i : Fin d) (j : Fin q) := (memLp_two_iff_integrable_sq
    ((measurable_pi_apply j).comp (hm₂ i)).aestronglyMeasurable).mp
      (admissible_coordinate_memLp h₂ i j)
  let a := halfLaw (phaseMeasure Ω μ)
  let b := halfLaw (phaseMeasure Ω ν)
  let σ := equalKernel μ ν
  let V := jointBarycentricVelocity a b v₁ v₂
  have hp : phaseMeasure Ω σ = a + b := phaseMeasure_equalKernel Ω μ ν
  have hvM := jointBarycentricVelocity_measurable a b hm₁ hm₂
  have hs₁' (i : Fin d) (j : Fin q) : Integrable (fun z ↦ (v₁ i z j)^2) a :=
    (hs₁ i j).smul_measure (by norm_num)
  have hs₂' (i : Fin d) (j : Fin q) : Integrable (fun z ↦ (v₂ i z j)^2) b :=
    (hs₂ i j).smul_measure (by norm_num)
  have hB := realKinetic_barycentric a b hm₁ hm₂ hs₁' hs₂'
  have hs (i : Fin d) (j : Fin q) : Integrable (fun z ↦ (V i z j)^2) (phaseMeasure Ω σ) := by
    rw [hp]; exact hB.1 i j
  have hV : AdmissibleVelocity Ω σ V := by
    refine ⟨fun i ↦ (hvM i).aestronglyMeasurable, ?_, ?_⟩
    · rw [action_eq_realKinetic hs]; exact ENNReal.ofReal_lt_top
    · intro i ψ hψ hc hsrc
      let t : WeakTest Ω q := ⟨i,ψ,hψ,hc,hsrc⟩
      rw [hp]
      have h1W := (originalWeakIntegrable t h₁).smul_measure (c := 1/2) (by norm_num)
      have h2W := (originalWeakIntegrable t h₂).smul_measure (c := 1/2) (by norm_num)
      change (∫ z, fderiv ℝ t.ψ z (Pi.single t.i 1,0) + fderiv ℝ t.ψ z (0,V t.i z) ∂(a+b)) = 0
      rw [jointBarycentricVelocity_weak t a b v₁ v₂ h1W h2W]
      simp only [a, b, halfLaw, integral_smul_measure]
      rw [h₁.2.2 i ψ hψ hc hsrc,h₂.2.2 i ψ hψ hc hsrc,smul_zero,add_zero]
  have hE₁ := huE.trans (kineticAction_congr_fields h1)
  have hE₂ := hwE.trans (kineticAction_congr_fields h2)
  have hL : realKinetic (phaseMeasure Ω μ) v₁ ≤ realKinetic (a+b) V := by
    have hC := hmin.trans (dirichletEnergy_le_action hV)
    rw [hE₁, action_eq_realKinetic (v := v₁) hs₁, action_eq_realKinetic hs, hp] at hC
    exact (ENNReal.ofReal_le_ofReal_iff (realKinetic_nonneg _ _)).mp hC
  have hC : realKinetic (phaseMeasure Ω μ) v₁ = realKinetic (phaseMeasure Ω ν) v₂ := by
    rw [hE₁, hE₂, action_eq_realKinetic (v := v₁) hs₁, action_eq_realKinetic (v := v₂) hs₂] at hEq
    exact (ENNReal.ofReal_eq_ofReal_iff (realKinetic_nonneg _ _) (realKinetic_nonneg _ _)).mp hEq
  have hBV := hB.2
  have heqRhs : realKinetic a v₁ + realKinetic b v₂ = realKinetic (phaseMeasure Ω μ) v₁ := by
    dsimp [a,b]; rw [realKinetic_half,realKinetic_half,← hC]; ring
  have hnon : 0 ≤ (1/2 : ℝ) * ∑ i : Fin d, ∑ j : Fin q, fluxDefect a b v₁ v₂ i j :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦
      fluxDefect_nonneg a b v₁ v₂ i j)))
  have hVE : realKinetic (a+b) V = realKinetic a v₁ + realKinetic b v₂ := by linarith
  have hagree := barycentric_agreement_of_action_eq a b hm₁ hm₂ hs₁' hs₂' hVE
  have hz₁ : ∀ᵐ z ∂phaseMeasure Ω μ, ∀ i, v₁ i z = V i z := by
    have h := hagree.1
    rw [show ae a = ae (phaseMeasure Ω μ) from ae_halfLaw _] at h
    exact h.mono fun z hz i ↦ (hz i).symm
  have hz₂ : ∀ᵐ z ∂phaseMeasure Ω ν, ∀ i, v₂ i z = V i z := by
    have h := hagree.2
    rw [show ae b = ae (phaseMeasure Ω ν) from ae_halfLaw _] at h
    exact h.mono fun z hz i ↦ (hz i).symm
  refine ⟨V, hvM, hV, admissibleVelocity_congr h₁ hz₁, admissibleVelocity_congr h₂ hz₂,
    ?_, (hE₁.trans (kineticAction_congr_fields hz₁)).symm,
    (hE₂.trans (kineticAction_congr_fields hz₂)).symm⟩
  rw [action_eq_realKinetic hs, hp, hVE, heqRhs, hE₁, action_eq_realKinetic (v := v₁) hs₁]

#print axioms commonVelocity_of_equalKernel_minimum
end
end WassersteinHarmonicMapUniqueness
