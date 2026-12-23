import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

namespace OrderValue
open Set

/-- If an open neighborhood of the exact optimizers is protected against a perturbation,
a uniform linear error bound protects the rest of a compact parameter set for small enough errors. -/
theorem compact_exact_after_small_perturbation {X : Type*} [TopologicalSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U)
    {g : X → ℝ} (hg : ContinuousOn g K)
    (hn : ∀ x ∈ K, 0≤g x) (hz : ∀ x ∈ K, g x=0 → x∈U)
    {C : ℝ} (hC : 0≤C) :
    ∃ ε : ℝ, 0<ε ∧ ∀ (e : ℝ), e≤ε → ∀ (x : X), x∈K →
      ∀ s : ℝ, g x-C*e≤s → (x∈U → 0≤s) → 0≤s := by
  have hp : ∀ x ∈ K\U, 0<g x := by
    intro x hx
    apply lt_of_le_of_ne (hn x hx.1)
    exact fun eq => hx.2 (hz x hx.1 eq.symm)
  obtain ⟨m, hm, lb⟩ := (hK.diff hU).exists_forall_le'
    (hg.mono diff_subset) hp
  have hden : 0<C+1 := by linarith only [hC]
  refine ⟨m/(C+1),div_pos hm hden,?_⟩
  intro e he x hx s hs hlocal
  by_cases hu : x∈U
  · exact hlocal hu
  · have hb := lb x ⟨hx,hu⟩
    have eps0 : 0≤m/(C+1) := (div_pos hm hden).le
    have hc := mul_le_mul_of_nonneg_left he hC
    have hd := mul_le_mul_of_nonneg_right (show C≤C+1 by linarith) eps0
    have ef : (C+1)*(m/(C+1))=m := by rw [mul_comm]; exact div_mul_cancel₀ _ hden.ne'
    linarith only [hb,hs,hc,hd,ef]

#print axioms compact_exact_after_small_perturbation
end OrderValue
