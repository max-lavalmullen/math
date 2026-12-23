import MathProofs.PersuasionEmpiricalConcentration
import MathProofs.PersuasionLikelihood

/-! A finite-horizon adaptive test budget. Fresh state sampling supplies the
per-history success probability; integration and a pathwise cap replace
any independence assumption about successive adaptively chosen queries. -/
open scoped BigOperators
namespace JointPriorBiasPersuasion
open Set MeasureTheory
noncomputable section

variable {H I : Type*} [MeasurableSpace H] [Fintype I]

def probeProgress (prior : I → ℝ) (E : Set H) (q : H → I → ℝ) (h : H) : ℝ :=
  E.indicator (fun h ↦ signalMass prior (q h)) h

theorem expected_progress_ge_exploration (prior : I → ℝ) {η : ℝ} (hη : 0 < η)
    (hp : ∀ i, η ≤ prior i) (hp1 : ∑ i, prior i = 1)
    (ν : Measure H) [IsProbabilityMeasure ν]
    (E : Set H) (hE : MeasurableSet E) (q : H → I → ℝ) (hqM : ∀ i, Measurable (fun h ↦ q h i))
    (hq : ∀ h ∈ E, q h ∈ likelihoodSimplex I) :
    η * ν.real E ≤ ∫ h, probeProgress prior E q h ∂ν := by
  have hval (h : H) (hh : h ∈ E) : signalMass prior (q h) ∈ Icc η 1 := by
    refine ⟨likelihood_probe_mass_bound (q h) prior (hq h hh).1 (hq h hh).2 hp,?_⟩
    change (∑ i, prior i*q h i) ≤ 1
    rw [← hp1]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_of_le_one_right (hη.le.trans (hp i)) (likelihood_probe_mem_unit (hq h hh) i).2
  have hM : Measurable (probeProgress prior E q) := by
    unfold probeProgress signalMass
    exact (Finset.measurable_sum _ (fun i _ ↦ measurable_const.mul (hqM i))).indicator hE
  have hB : ∀ h, probeProgress prior E q h ∈ Icc (0:ℝ) 1 := by
    intro h
    by_cases hh : h ∈ E
    · rw [probeProgress, indicator_of_mem hh]
      exact ⟨hη.le.trans (hval h hh).1,(hval h hh).2⟩
    · rw [probeProgress,indicator_of_notMem hh]
      exact ⟨le_rfl,by norm_num⟩
  have hPint : Integrable (probeProgress prior E q) ν :=
    Integrable.of_mem_Icc 0 1 hM.aemeasurable (ae_of_all _ hB)
  have hconst : Integrable (E.indicator (fun _ : H ↦ η)) ν :=
    (integrable_const _).indicator hE
  calc
    η * ν.real E = ∫ h, E.indicator (fun _ : H ↦ η) h ∂ν := by
      rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := by
      apply integral_mono hconst hPint
      intro h
      by_cases hh : h ∈ E
      · simp only [probeProgress,indicator_of_mem hh]
        exact (hval h hh).1
      · simp only [probeProgress,indicator_of_notMem hh,le_refl]

theorem expected_adaptive_exploration_budget (prior : I → ℝ) {η : ℝ} (hη : 0 < η)
    (hp : ∀ i, η ≤ prior i) (hp1 : ∑ i, prior i = 1) (T : ℕ)
    (ν : ℕ → Measure H) (hν : ∀ n, IsProbabilityMeasure (ν n))
    (E : ℕ → Set H) (hE : ∀ n, MeasurableSet (E n)) (q : ℕ → H → I → ℝ)
    (hM : ∀ n i, Measurable (fun h ↦ q n h i))
    (hq : ∀ n h, h ∈ E n → q n h ∈ likelihoodSimplex I)
    (N : ℝ)
    (hbudget : (∑ k ∈ Finset.range T, ∫ h, probeProgress prior (E k) (q k) h ∂(ν k)) ≤ N) :
    (∑ k ∈ Finset.range T, (ν k).real (E k)) ≤ N/η := by
  apply (le_div_iff₀ hη).mpr
  rw [mul_comm,Finset.mul_sum]
  apply le_trans _ hbudget
  apply Finset.sum_le_sum
  intro k _
  letI := hν k
  exact expected_progress_ge_exploration prior hη hp hp1 (ν k) (E k)
    (hE k) (q k) (hM k) (hq k)

#print axioms expected_adaptive_exploration_budget

end
end JointPriorBiasPersuasion
