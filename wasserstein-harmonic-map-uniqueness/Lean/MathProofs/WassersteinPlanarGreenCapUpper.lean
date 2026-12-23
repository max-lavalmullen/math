import MathProofs.WassersteinPlanarGreenBound
import MathProofs.WassersteinGreenCapUpper

/-! The exterior Green-to-cap upper bound in dimension two, with no
logarithmic scale loss. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
local notation "P" => SourceEuclidean 2

theorem canonicalPlanarGreenCandidate_exterior_cap_upper {Ω : Set P} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ) :
    ∃ A > (0:ℝ), ∃ r₀ > 0, ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      ∀ p x : Ω, dist (p:P) y ≤ r/2 → r < dist (x:P) y →
        canonicalGreenCandidate oΩ κ p (x:P) ≤
          A*(ambientHarmonicFiber κ x).real (closedBall y (32*r)) := by
  obtain ⟨K,K0,rK,rK0,est⟩ := planarGreenCandidate_uniform_exterior_bound oΩ bΩ ch hR sub κ rep
  obtain ⟨ρ,hρ,r₀,r₀0,decay⟩ := canonical_rigid_exterior_geometric_decay oΩ bΩ ch hR sub κ rep
  refine ⟨(1-ρ)⁻¹*K,mul_pos (inv_pos.mpr (sub_pos.mpr hρ.2)) K0,
    min rK (r₀/32),lt_min rK0 (by positivity),?_⟩
  intro y hy r hr p x py xy
  have r1 := hr.2.trans_le (min_le_left rK (r₀/32))
  have r2 := hr.2.trans_le (min_le_right rK (r₀/32))
  apply canonicalGreenCandidate_exterior_cap_upper_of_bound oΩ bΩ ch hR sub κ rep hρ.2 hr.1 K0.le p py _ _ x xy
  · intro z hz
    have nt : dist (z:P) y ≤ (32*r)/(2*8^1) := by norm_num; linarith
    simpa only [pow_one] using decay y hy (32*r) ⟨by linarith [hr.1],by linarith [r2]⟩ 1 z nt
  · exact fun z hz ↦ est y hy r ⟨hr.1,r1⟩ p z py hz

#print axioms canonicalPlanarGreenCandidate_exterior_cap_upper
end
end WassersteinHarmonicMapUniqueness
