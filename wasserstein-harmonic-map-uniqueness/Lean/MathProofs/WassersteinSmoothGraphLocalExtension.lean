import MathProofs.WassersteinSmoothPlateau

/-! A local smooth graph patch can be extended with globally bounded
slope and globally Lipschitz derivative. These bounds are not asserted
uniform in a smoothing sequence. -/
open Set Filter Metric InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X]

theorem smooth_graph_on_compact_extend_for_H2 {g : X → ℝ} (gs : ContDiff ℝ ∞ g)
    {K U : Set X} (Kc : IsCompact K) (oU : IsOpen U) (ku : K ⊆ U) :
    ∃ h : X → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ EqOn h g K ∧
      tsupport h ⊆ U ∧ (∃ B : ℝ, ∀ x, ‖fderiv ℝ h x‖ ≤ B) ∧
      ∃ L : ℝ≥0, LipschitzWith L (fderiv ℝ h) := by
  obtain ⟨χ,χs,χc,χU,_,χ1⟩ := compact_exists_smooth_plateau Kc oU ku
  let h := χ*g
  have hs : ContDiff ℝ ∞ h := χs.mul gs
  have hc : HasCompactSupport h := χc.mul_right
  have hd := ((contDiff_infty.mp hs) 2).fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)
  have dc := hc.fderiv (𝕜 := ℝ)
  refine ⟨h,hs,hc,fun x hx => ?_,tsupport_mul_subset_left.trans χU,
    dc.exists_bound_of_continuous hd.continuous,?_⟩
  · change χ x*g x = g x
    rw [χ1 x hx,one_mul]
  · exact ContDiff.lipschitzWith_of_hasCompactSupport dc hd (by norm_num)

#print axioms smooth_graph_on_compact_extend_for_H2
end
end WassersteinHarmonicMapUniqueness
