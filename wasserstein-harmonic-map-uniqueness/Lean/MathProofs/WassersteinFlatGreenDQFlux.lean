import MathProofs.WassersteinCanonicalGreenFlatDirichlet
import MathProofs.WassersteinLocalizedDQTest

/-! The actual flattened Green flux admits the translated Dirichlet
difference-quotient cancellation, including tests reaching the flat side. -/
open Set Filter Metric MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 1500000 in
theorem canonicalGreen_flattened_DQ_cancel
    {Ω : Set E} (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) {s : ℝ} (s0 : 0 < s) (inside : closedBall (p:E) s ⊆ Ω)
    (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g)
    {L : ℝ} (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L)
    {D : Set E} (hD : MeasurableSet D)
    (loc : D ⊆ (euclideanGraphChart i g gs.continuous) ⁻¹' (Ω \ closedBall (p:E) s)) :
    let C := euclideanGraphChart i g gs.continuous
    let G := C ⁻¹' Ω
    ∃ (v : zeroDirichletGraph G) (F : Lp E 2 ℒ),
      (canonicalGreenCandidate oΩ κ p ∘ C) =ᵐ[(ℒ).restrict D] (⇑v.val.1) ∧
      (fun x => chartFiber C x (gradient (canonicalGreenCandidate oΩ κ p) (C x))) =ᵐ[(ℒ).restrict D]
        (⇑v.val.2) ∧
      ⇑F =ᵐ[ℒ] (fun x => chartEnergyCoefficient C x (v.val.2 x)) ∧
      ∀ (S : Set E) (a : E) (k : ℝ) (χ : E → ℝ), ContDiff ℝ ∞ χ →
        ∀ (M N : ℝ), (∀ x, ‖χ x‖ ≤ M) → (∀ x, ‖gradient χ x‖ ≤ N) →
          G ∩ tsupport χ ⊆ S →
          ((fun x => x+a) ⁻¹' G) ∩ tsupport χ ⊆ S →
          S ⊆ D → (fun x => x-a) ⁻¹' S ⊆ D →
          ∫ x : E, inner ℝ (k • (F (x+a)-F x))
            (χ x • (k • (v.val.2 (x+a)-v.val.2 x)) +
              (k*(v.val.1 (x+a)-v.val.1 x)) • gradient χ x) ∂ℒ = 0 := by
  let C := euclideanGraphChart i g gs.continuous
  let G := C ⁻¹' Ω
  change ∃ (v : zeroDirichletGraph G) (F : Lp E 2 ℒ), _
  obtain ⟨v,vs,vg,vw⟩ := canonicalGreen_flattened_all_tests oΩ bΩ R0 sub κ rep hd p s0 inside
    i gs hL hD loc
  have si := (euclideanGraphChart_smooth i gs).2
  obtain ⟨B,_,hi⟩ := euclideanGraphChart_bounded_derivatives i gs hL
  obtain ⟨F,hF⟩ := chartEnergyCoefficient_l2 C si hi v.val.2
  have weak (t : zeroDirichletGraph D) : inner ℝ F t.val.2 = 0 := by
    rw [L2.inner_def]
    exact (integral_congr_ae (hF.mono fun x h => congrArg (fun y => inner ℝ y (t.val.2 x)) h)).trans (vw t)
  refine ⟨v,F,vs,vg,hF,?_⟩
  intro S a k χ hs M N B' N' h0 h1 h2 h3
  exact localized_graph_DQ_cancellation v F weak a k hs B' N' h0 h1 h2 h3

#print axioms canonicalGreen_flattened_DQ_cancel
end
end WassersteinHarmonicMapUniqueness
