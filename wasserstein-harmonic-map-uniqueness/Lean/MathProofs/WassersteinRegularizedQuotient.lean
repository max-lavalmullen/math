import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Support

/-! Dividing by the stationary density floor does not require global
positivity: off the closed flux support the drift is locally zero. -/
open Set Filter Function
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem regularized_quotient_smooth {n : WithTop ℕ∞} {K : Set E} (hK : IsClosed K)
    {r : E → ℝ} {j : E → H} (hr : ContDiff ℝ n r) (hj : ContDiff ℝ n j)
    (rpos : ∀ x ∈ K, 0 < r x) (j0 : ∀ x ∉ K, j x = 0) :
    let b (x : E) := (r x)⁻¹ • j x
    ContDiff ℝ n b ∧ tsupport b ⊆ K ∧ ∀ x, r x • b x = j x := by
  intro b
  have b0 (x) (hx : x ∉ K) : b x = 0 := by simp [b,j0 x hx]
  refine ⟨contDiff_iff_contDiffAt.mpr fun x ↦ ?_, ?_, ?_⟩
  · by_cases hx : x ∈ K
    · exact (hr.contDiffAt.inv (rpos x hx).ne').smul hj.contDiffAt
    · have he : ∀ᶠ y in 𝓝 x, y ∉ K := hK.isOpen_compl.mem_nhds hx
      have h : b =ᶠ[𝓝 x] fun _ ↦ (0:H) := he.mono fun y hy ↦ b0 y hy
      exact (contDiffAt_const : ContDiffAt ℝ n (fun _ : E ↦ (0:H)) x).congr_of_eventuallyEq h
  · apply closure_minimal _ hK
    exact fun x hx ↦ by by_contra h; exact hx (b0 x h)
  · intro x
    by_cases hx : x ∈ K
    · simp [b,smul_smul,(rpos x hx).ne']
    · rw [b0 x hx,j0 x hx,smul_zero]

omit [NormedSpace ℝ E] in
theorem regularized_quotient_hasCompactSupport {K : Set E} (hK : IsCompact K)
    {r : E → ℝ} {j : E → H} (j0 : ∀ x ∉ K, j x = 0) :
    HasCompactSupport (fun x ↦ (r x)⁻¹ • j x) := by
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra h
  exact hx (by simp [j0 x h])

#print axioms regularized_quotient_smooth
#print axioms regularized_quotient_hasCompactSupport
end
end WassersteinHarmonicMapUniqueness
