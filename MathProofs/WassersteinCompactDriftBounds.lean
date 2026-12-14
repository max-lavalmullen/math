import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace
import Mathlib.Analysis.Normed.Group.Bounded

/-! Uniform derivative bounds on a compact time window for a smooth
drift supported on one compact spatial region. -/
open Set Function
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem compact_time_drift_jet_bound {K : Set E} (cK : IsCompact K) {a b : ℝ}
    {v : ℝ × E → H} (hv : ContDiff ℝ 2 v) (hK : tsupport v ⊆ univ ×ˢ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ z,
      ‖v (t,z)‖ ≤ C ∧ ‖fderiv ℝ v (t,z)‖ ≤ C ∧
        ‖fderiv ℝ (fderiv ℝ v) (t,z)‖ ≤ C := by
  let F (x : ℝ × E) := ‖v x‖ + ‖fderiv ℝ v x‖ + ‖fderiv ℝ (fderiv ℝ v) x‖
  have h1 : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hF : Continuous F := (hv.continuous.norm.add h1.continuous.norm).add
    ((h1.continuous_fderiv le_rfl).norm)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod cK).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun t ht z ↦ ?_⟩
  by_cases hz : z ∈ K
  · have he : ‖F (t,z)‖ ≤ max C 0 := (hC (t,z) ⟨ht,hz⟩).trans (le_max_left _ _)
    have n0 := norm_nonneg (v (t,z))
    have n1 := norm_nonneg (fderiv ℝ v (t,z))
    have n2 := norm_nonneg (fderiv ℝ (fderiv ℝ v) (t,z))
    rw [Real.norm_of_nonneg (add_nonneg (add_nonneg n0 n1) n2)] at he
    change ‖v (t,z)‖ + ‖fderiv ℝ v (t,z)‖ + ‖fderiv ℝ (fderiv ℝ v) (t,z)‖ ≤ max C 0 at he
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hz' : (t,z) ∉ tsupport v := fun h ↦ hz (hK h).2
    have hd : v (t,z) = 0 := by
      by_contra hn
      exact hz' (subset_closure hn)
    have hD := fderiv_of_notMem_tsupport ℝ hz'
    have hD2 := fderiv_of_notMem_tsupport ℝ
      (fun h ↦ hz' (tsupport_fderiv_subset ℝ h) : (t,z) ∉ tsupport (fderiv ℝ v))
    rw [hd,hD,hD2]
    simp only [norm_zero, ContinuousLinearMap.opNorm_zero]
    exact ⟨le_max_right _ _,le_max_right _ _,le_max_right _ _⟩

theorem compact_time_drift_uniform_lipschitz {K : Set E} (cK : IsCompact K) {a b : ℝ}
    {v : ℝ × E → H} (hv : ContDiff ℝ 2 v) (hK : tsupport v ⊆ univ ×ˢ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc a b ×ˢ (univ : Set E), ∀ y ∈ Icc a b ×ˢ (univ : Set E),
      ‖v y-v x‖ ≤ C * ‖y-x‖ ∧ ‖fderiv ℝ v y-fderiv ℝ v x‖ ≤ C * ‖y-x‖ := by
  obtain ⟨C,C0,hC⟩ := compact_time_drift_jet_bound (a:=a) (b:=b) cK hv hK
  have h1 : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have cs : Convex ℝ (Icc a b ×ˢ (univ : Set E)) := (convex_Icc _ _).prod convex_univ
  refine ⟨C,C0,fun x hx y hy ↦ ⟨?_,?_⟩⟩
  · exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
      (fun z _ ↦ (hv.differentiable (by norm_num) z)) (fun z hz ↦ (hC z.1 hz.1 z.2).2.1) cs hx hy
  · exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
      (fun z _ ↦ h1.differentiable_one z) (fun z hz ↦ (hC z.1 hz.1 z.2).2.2) cs hx hy

#print axioms compact_time_drift_uniform_lipschitz
#print axioms compact_time_drift_jet_bound
end
end WassersteinHarmonicMapUniqueness
