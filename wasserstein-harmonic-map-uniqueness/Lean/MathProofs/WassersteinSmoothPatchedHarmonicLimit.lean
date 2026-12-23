import MathProofs.WassersteinSmoothChartExhaustion
import MathProofs.WassersteinCanonicalGreenExhaustion
import MathProofs.WassersteinCutoffWeakConvergence

/-! There are actual smooth-patch Dirichlet approximants whose canonical harmonic
    measures converge on the cutoff tests needed for reverse Hölder transfer. -/
open Set Metric Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff NNReal
namespace WassersteinHarmonicMapUniqueness
open MathProofs.WassersteinLocalDomainReplacement
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)

set_option maxHeartbeats 2400000 in
theorem exists_smooth_patched_harmonic_weak_approximation
    (i : Fin (d+1)) (T : E ≃ₗᵢ[ℝ] E) (a : E)
    {Ω U : Set E} (oΩ : IsOpen Ω) (oU : IsOpen U)
    (bΩ : Bornology.IsBounded Ω) (conn : IsConnected Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R) (hd : 2 ≤ d+1)
    {g : X → ℝ} {L : ℝ≥0} (gL : LipschitzWith L g)
    (hΩ : Ω ∩ U = sobRigidEpigraph i T a g ∩ U)
    (η : Kernel Ω (frontier Ω)) [IsMarkovKernel η] (repη : CanonicalWeakLiftKernel η)
    (p : Ω) (pU : (p:E) ∉ U)
    (x₀ : X) {ρ : ℝ} (hρ : 0 < ρ)
    (hgraph : ∀ x ∈ closedBall x₀ ρ, replacementChart i T a (x,g x) ∈ U) :
    ∃ (D : ℕ → Set E) (b : ℕ → X → ℝ) (L' : ℝ≥0)
      (pD : ∀ n, (p:E) ∈ D n) (κ : ∀ n, Kernel (D n) (frontier (D n))),
      (∀ n, IsOpen (D n) ∧ D n ⊆ Ω ∧ Bornology.IsBounded (D n) ∧
        IsConnected (D n) ∧ HasRigidLipschitzBoundaryCharts (D n)) ∧ Monotone D ∧
      (∀ n, IsMarkovKernel (κ n) ∧ CanonicalWeakLiftKernel (κ n)) ∧
      (∀ n, ContDiff ℝ ∞ (b n) ∧ LipschitzWith L (b n)) ∧
      (∀ x, Tendsto (fun n => b n x) atTop (𝓝 (g x))) ∧
      (∀ n, ∃ c : X → ℝ, LipschitzWith L' c ∧
        D n ∩ U = sobRigidEpigraph i T a c ∩ U ∧
        (∀ x ∈ closedBall x₀ (ρ/2), c x = b n x)) ∧
      ∀ χ : E → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
        (p:E) ∉ tsupport χ → ∀ f : BoundedContinuousFunction E ℝ,
        Tendsto (fun n ↦ ∫ x, f x ∂cutoffBoundaryMeasure (ambientHarmonicFiber (κ n) ⟨p,pD n⟩) χ)
          atTop (𝓝 (∫ x, f x ∂cutoffBoundaryMeasure (ambientHarmonicFiber η p) χ)) := by
  obtain ⟨D,b,L',e,hD,mono,hexh,eh,hfront,hb,hbt,hchart⟩ :=
    exists_smooth_inner_replacement_exhaustion i T a oΩ oU bΩ conn ch gL hΩ p.property pU x₀ hρ hgraph
  let pD (n : ℕ) := (hD n).2.2.2.2.2
  have hSub (n : ℕ) : D n ⊆ Ω := (hD n).2.1
  have oD (n : ℕ) : IsOpen (D n) := (hD n).1
  have notfull : Ω ≠ univ := by
    let x := replacementChart i T a (x₀,g x₀)
    have xu := hgraph x₀ (mem_closedBall_self hρ.le)
    intro h
    have e : x ∈ sobRigidEpigraph i T a g ∩ U := hΩ ▸ ⟨h.symm ▸ mem_univ x,xu⟩
    have ex : g x₀ < g x₀ := by
      have ee := e.1
      change (replacementChart i T a).symm x ∈ strictEpi g at ee
      change (replacementChart i T a).symm ((replacementChart i T a) (x₀,g x₀)) ∈ strictEpi g at ee
      rwa [(replacementChart i T a).symm_apply_apply] at ee
    exact (lt_irrefl _) ex
  have dnot (n : ℕ) : D n ≠ univ := fun hh => notfull (Set.eq_univ_of_univ_subset (hh ▸ hSub n))
  have kExists (n : ℕ) := canonical_weak_lift_kernel_exists (oD n) R0 ((hSub n).trans sub)
  choose κ kP kR using kExists
  letI : ∀ n, IsMarkovKernel (κ n) := kP
  refine ⟨D,b,L',pD,κ,(fun n => ?_),mono,(fun n => ⟨kP n,kR n⟩),hb,hbt,hchart,?_⟩
  · exact ⟨(hD n).1,(hD n).2.1,(hD n).2.2.1,(hD n).2.2.2.1,(hD n).2.2.2.2.1⟩
  · intro χ χs χc χb χp f
    let μj (n : ℕ) := ambientHarmonicFiber (κ n) ⟨p,pD n⟩
    let μ := ambientHarmonicFiber η p
    letI : ∀ n, IsProbabilityMeasure (μj n) := fun n =>
      ambientHarmonicFiber_probability (κ n) ⟨p,pD n⟩
    letI : IsProbabilityMeasure μ := ambientHarmonicFiber_probability η p
    change Tendsto (fun n ↦ ∫ x, f x ∂cutoffBoundaryMeasure (μj n) χ) atTop
      (𝓝 (∫ x, f x ∂cutoffBoundaryMeasure μ χ))
    apply cutoff_measure_weak_convergence_of_smooth_tests μj μ χs χc χb χp _ f
    intro ψ ψs ψc ψp
    have P := canonical_boundary_pairing_limit_of_chart_exhaustion oΩ oD bΩ ch
      (fun n => (hD n).2.2.2.2.1) conn.isPreconnected
      (fun n => (hD n).2.2.2.1.isPreconnected) hSub dnot R0 sub hd κ kR η repη
      (p:E) p.property pD eh hfront hexh ψs ψc ψp
    have lj (n : ℕ) : (∫ x, ψ x ∂μj n) = ∫ y : frontier (D n), ψ y ∂κ n ⟨p,pD n⟩ :=
      integral_map measurable_subtype_coe.aemeasurable ψs.continuous.aestronglyMeasurable
    have l : (∫ x, ψ x ∂μ) = ∫ y : frontier Ω, ψ y ∂η p :=
      integral_map measurable_subtype_coe.aemeasurable ψs.continuous.aestronglyMeasurable
    simp_rw [lj,l]
    exact P

#print axioms exists_smooth_patched_harmonic_weak_approximation
end
end WassersteinHarmonicMapUniqueness
