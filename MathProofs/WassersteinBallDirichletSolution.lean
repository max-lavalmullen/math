import MathProofs.WassersteinBallDirichletContinuous
import MathProofs.WassersteinRadialOrthogonal

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 500000
variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem kernel_extension_hasInteriorRadialMean {Ω : Set E} (oΩ : IsOpen Ω)
    {B : ℝ} (hB : 0 ≤ B) (oSub : Ω ⊆ Metric.closedBall 0 B) (hd : 0 < d)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ]
    (rep : ∀ (x : Ω) (f : C(frontier Ω,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω f v →
        (∫ z, f z ∂κ x) = v x)
    {f : frontier Ω → ℝ} (fm : Measurable f) {M : ℝ} (fb : ∀ z, ‖f z‖ ≤ M) :
    HasInteriorRadialMean Ω (harmonicBorelExtension κ f) := by
  intro x hx r R hr hR S
  let c : Ω := ⟨x,hx⟩
  let u := harmonicBorelExtension κ f
  have H (z : Ω) : u z = ∫ b, f b ∂κ z := dif_pos z.property
  change u c = normalizedRadialAverage u r c
  rw [H,source_boundary_harmonic_borel_radial oΩ hB oSub hd κ rep fm fb c hr hR S]
  simp_rw [← H,sourceRadialProbability_integral oΩ c hr u]
  refine setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ (fun y hy ↦ ?_))
  have Z : normalizedRadialDensity (d := d) (c:E) r y = 0 := by
    by_contra hn
    exact hy (S (Metric.closedBall_subset_closedBall hR.le
      (normalizedRadialDensity_support (d := d) hr c hn)))
  simp [Z]

theorem ball_harmonic_dirichlet_solution (c : E) {R : ℝ} (R0 : 0 < R) (hd : 0 < d)
    (μ : Metric.ball c R → ProbabilityMeasure (frontier (Metric.ball c R)))
    (μc : Continuous μ)
    (rep : ∀ (x : Metric.ball c R) (f : C(frontier (Metric.ball c R),ℝ)) (v : E → ℝ),
      SmoothDirichletTrace (Metric.ball c R) f v →
        (∫ z, f z ∂(μ x : Measure (frontier (Metric.ball c R)))) = v x)
    (f : BoundedContinuousFunction (frontier (Metric.ball c R)) ℝ) :
    ∃ u : E → ℝ, ContinuousOn u (Metric.closedBall c R) ∧ HasInteriorRadialMean (Metric.ball c R) u ∧
      (∀ x : Metric.ball c R, u x = ∫ z, f z ∂(μ x : Measure (frontier (Metric.ball c R)))) ∧
      (∀ p : frontier (Metric.ball c R), u p = f p) := by
  let Ω := Metric.ball c R
  let K := Metric.closedBall c R
  obtain ⟨U,Ui,Ub⟩ := ball_harmonic_measure_closed_extension c R0 μ μc rep
  let w (x : K) := ∫ z, f z ∂(U x : Measure (frontier Ω))
  have wc : Continuous w := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp U.continuous
  let u : E → ℝ := Function.extend (Subtype.val : K → E) w (fun _ ↦ 0)
  have Ueq (x : K) : u x = w x := Subtype.val_injective.extend_apply _ _ _
  have uc : ContinuousOn u K := by
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun x : K ↦ u x)
    simpa only [Ueq] using wc
  have ui (x : Ω) : u x = ∫ z, f z ∂(μ x : Measure (frontier Ω)) := by
    rw [Ueq (⟨x,Metric.ball_subset_closedBall x.property⟩ : K)]
    unfold w
    rw [Ui]
  have ub (p : frontier Ω) : u p = f p := by
    rw [Ueq (⟨p,Metric.sphere_subset_closedBall (Metric.frontier_ball_subset_sphere p.property)⟩ : K)]
    unfold w
    rw [Ub]
    exact integral_dirac _ _
  let κ := continuousProbabilityKernel μc
  haveI : IsMarkovKernel κ := continuousProbabilityKernel_isMarkov μc
  have bs : Ω ⊆ Metric.closedBall 0 (‖c‖+R) := by
    intro x hx
    have H : dist x c < R := hx
    change dist x 0 ≤ ‖c‖ + R
    apply (dist_triangle x c (0:E)).trans
    rw [dist_zero_right]
    linarith
  have hrep : ∀ (x : Ω) (g : C(frontier Ω,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω g v →
        (∫ z, g z ∂κ x) = v x := rep
  have he := kernel_extension_hasInteriorRadialMean Metric.isOpen_ball
    (by positivity : (0:ℝ) ≤ ‖c‖+R) bs hd κ hrep f.continuous.measurable f.norm_coe_le_norm
  refine ⟨u,uc,he.congr ?_,ui,ub⟩
  intro x hx
  exact (dif_pos hx).trans (ui ⟨x,hx⟩).symm

#print axioms kernel_extension_hasInteriorRadialMean
#print axioms ball_harmonic_dirichlet_solution
end
end WassersteinHarmonicMapUniqueness
