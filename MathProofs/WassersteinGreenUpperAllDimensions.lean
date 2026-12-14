import MathProofs.WassersteinGreenSymmetry
import MathProofs.WassersteinPlanarGreenCapUpper

/-! The exterior cap upper comparison in every ambient dimension at
least two, oriented with the observation pole outside and the Green
evaluation point near the boundary. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem canonicalGreenCandidate_cap_upper_all_dimensions {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) :
    ∃ A > (0:ℝ), ∃ r₀ > 0, ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      ∀ x p : Ω, r < dist (x:E) y → dist (p:E) y ≤ r/2 →
        canonicalGreenCandidate oΩ κ x (p:E) ≤
          A*r^(2-((d+1:ℕ):ℝ))*(ambientHarmonicFiber κ x).real (closedBall y (32*r)) := by
  by_cases h : d = 1
  · subst d
    obtain ⟨A,A0,r₀,r₀0,est⟩ := canonicalPlanarGreenCandidate_exterior_cap_upper oΩ bΩ ch hR sub κ rep
    refine ⟨A,A0,r₀,r₀0,?_⟩
    intro y hy r hr x p xp py
    rw [canonicalGreenCandidate_symmetric oΩ hR sub κ rep hd x p]
    simpa only [show (2:ℝ)-((1+1:ℕ):ℝ) = 0 by norm_num,Real.rpow_zero,mul_one] using est y hy r hr p x py xp
  · have hn : 2 < d+1 := by omega
    obtain ⟨A,A0,r₀,r₀0,est⟩ := canonicalGreenCandidate_exterior_cap_upper oΩ bΩ ch hR sub κ rep hn
    let e : ℝ := 2-((d+1:ℕ):ℝ)
    refine ⟨A*((1:ℝ)/2)^e,mul_pos A0 (Real.rpow_pos_of_pos (by norm_num) _),r₀,r₀0,?_⟩
    intro y hy r hr x p xp py
    rw [canonicalGreenCandidate_symmetric oΩ hR sub κ rep hd x p]
    have eq : A*(r/2)^e = (A*((1:ℝ)/2)^e)*r^e := by
      rw [show r/2 = (1/2)*r by ring,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hr.1.le,← mul_assoc]
    exact (est y hy r hr p x py xp).trans_eq (congrArg (fun a ↦ a*(ambientHarmonicFiber κ x).real
      (closedBall y (32*r))) eq)

#print axioms canonicalGreenCandidate_cap_upper_all_dimensions
end
end WassersteinHarmonicMapUniqueness
