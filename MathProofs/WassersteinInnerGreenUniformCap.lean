import MathProofs.WassersteinCanonicalGreenDomainMonotone
import MathProofs.WassersteinFixedPoleGreenBulkNormalize

/-! The actual Green functions of all smooth inner replacements are
uniformly controlled by the original harmonic mass of a fixed cap,
even when their support cap is strictly larger. -/
open Set Metric Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

set_option maxHeartbeats 2200000 in
theorem uniform_inner_green_on_enlarged_fixed_cap
    {Ω : Set E} (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty)
    (conΩ : IsPreconnected Ω) (chΩ : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (η : Kernel Ω (frontier Ω)) [IsMarkovKernel η] (repη : CanonicalWeakLiftKernel η)
    (hd : 2 ≤ d+1) (p : Ω) (m : ℕ) :
    ∃ U > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      ∀ {D : Set E} (oD : IsOpen D) (conD : IsPreconnected D) (DΩ : D ⊆ Ω)
        (chD : HasRigidLipschitzBoundaryCharts D) (κ : Kernel D (frontier D))
        [IsMarkovKernel κ] (repκ : CanonicalWeakLiftKernel κ) (pD : (p:E) ∈ D),
        ∀ x ∈ (D \ {(p:E)}) ∩ closedBall y ((2:ℝ)^m*r),
          ‖canonicalGreenCandidate oD κ ⟨p,pD⟩ x‖ ≤
            U*r^(2-((d+1:ℕ):ℝ))*(ambientHarmonicFiber η p).real (closedBall y r) := by
  let n : ℕ := d+1
  let μ := ambientHarmonicFiber η p
  letI : IsProbabilityMeasure μ := ambientHarmonicFiber_probability η p
  obtain ⟨M,M0,rM,rM0,green⟩ := fixed_pole_Green_sup_le_same_closed_cap oΩ bΩ ne conΩ chΩ R0 sub η repη hd p
  obtain ⟨K,K0,rK,rK0,dbl⟩ := fixed_pole_closed_cap_doubling oΩ bΩ ne conΩ chΩ R0 sub η repη hd p
  let V := (2:ℝ)^m
  have V0 : 0 < V := by dsimp [V]; positivity
  let r₀ := min rM rK / V
  let U := M*V^(2-(n:ℝ))*K^m
  have U0 : 0 < U := by dsimp [U]; positivity
  have r00 : 0 < r₀ := div_pos (lt_min rM0 rK0) V0
  refine ⟨U,U0,r₀,r00,?_⟩
  intro y hy r hr D oD conD DΩ chD κ kP repκ pD x hx
  have nD : D ≠ univ := by
    rcases ne with ⟨z,hz⟩
    intro e
    exact hz (DΩ (e.symm ▸ mem_univ z))
  have R1 : V*r < min rM rK := by
    have h := (lt_div_iff₀ V0).mp hr.2
    rwa [mul_comm] at h
  have rpos : 0 < V*r := mul_pos V0 hr.1
  have hit := green y hy (V*r) ⟨rpos,R1.trans_le (min_le_left _ _)⟩ x ⟨DΩ hx.1.1,hx.2⟩
  have H := canonicalGreenCandidate_mono_domain oD oΩ bΩ conΩ DΩ nD chD chΩ
    R0 sub κ repκ η repη ⟨p,pD⟩ hd x hx.1.1
  have P := canonicalGreenCandidate_positive oD (bΩ.subset DΩ) conD chD R0 (DΩ.trans sub) κ
    repκ ⟨p,pD⟩ hd x hx.1
  rw [Real.norm_of_nonneg P.le]
  refine H.trans (hit.trans ?_)
  have dm : μ.real (closedBall y (V*r)) ≤ K^m*μ.real (closedBall y r) :=
    closed_cap_doubling_iterate K0.le hr.1 (dbl y hy) m (R1.trans_le (min_le_right _ _))
  have vm : 0 ≤ M*(V*r)^(2-(n:ℝ)) := by positivity
  change M*(V*r)^(2-(n:ℝ))*μ.real (closedBall y (V*r)) ≤ _
  refine (mul_le_mul_of_nonneg_left dm vm).trans_eq ?_
  rw [Real.mul_rpow V0.le hr.1.le]
  simp only [U,n,μ]
  ring

#print axioms uniform_inner_green_on_enlarged_fixed_cap
end
end WassersteinHarmonicMapUniqueness
