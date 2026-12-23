import MathProofs.WassersteinBallBoundaryConcentration

/-! The harmonic kernel of an open ball converges weakly to the point mass
at every boundary point, with no restriction on the interior approach. -/
open MeasureTheory Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 500000

theorem probability_tendsto_dirac_of_vanishing_tails {X I : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {F : Filter I} (μ : I → ProbabilityMeasure X) (p : X)
    (tails : ∀ δ > 0,
      Tendsto (fun i ↦ (μ i : Measure X).real {x | δ ≤ dist x p}) F (𝓝 0)) :
    Tendsto μ F (𝓝 (⟨Measure.dirac p, Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure X)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  change Tendsto (fun i ↦ ∫ x, f x ∂(μ i : Measure X)) F (𝓝 (∫ x, f x ∂Measure.dirac p))
  rw [show (∫ x, f x ∂(Measure.dirac p)) = f p from integral_dirac _ _]
  rw [Metric.tendsto_nhds]
  intro ε ε0
  obtain ⟨δ,δ0,δcond⟩ := Metric.continuousAt_iff.mp (show ContinuousAt (⇑f) p from f.continuous.continuousAt) (ε/2) (by positivity)
  let T := {x : X | δ ≤ dist x p}
  have Tm : MeasurableSet T :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
  let C := 2 * ‖f‖
  have Cn : 0 ≤ C := by dsimp [C]; positivity
  have Hlim : Tendsto (fun i ↦ ε/2 + C * (μ i : Measure X).real T) F (𝓝 (ε/2)) := by
    simpa [T] using tendsto_const_nhds.add (tendsto_const_nhds.mul (tails δ δ0))
  filter_upwards [Hlim.eventually_lt_const (by linarith : ε/2 < ε)] with i hi
  have If : Integrable (⇑f) (μ i : Measure X) := f.integrable _
  have Ig : Integrable (fun x ↦ f x - f p) (μ i : Measure X) := If.sub (integrable_const _)
  have Ib : Integrable (fun x ↦ ε/2 + T.indicator (fun _ ↦ C) x) (μ i : Measure X) :=
    (integrable_const _).add ((integrable_const _).indicator Tm)
  have bound (x : X) : ‖f x - f p‖ ≤ ε/2 + T.indicator (fun _ ↦ C) x := by
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]
      have H := norm_sub_le (f x) (f p)
      have Hx := f.norm_coe_le_norm x
      have Hp := f.norm_coe_le_norm p
      exact H.trans ((add_le_add Hx Hp).trans (by dsimp [C]; linarith only [ε0]))
    · rw [indicator_of_notMem hx,add_zero]
      exact (show dist (f x) (f p) ≤ ε/2 from
        (δcond (lt_of_not_ge hx)).le)
  rw [dist_eq_norm]
  calc
    _ = ‖∫ x, (f x - f p) ∂(μ i : Measure X)‖ := by
      rw [integral_sub If (integrable_const _),integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    _ ≤ ∫ x, ‖f x - f p‖ ∂(μ i : Measure X) := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ε/2 + T.indicator (fun _ ↦ C) x ∂(μ i : Measure X) := integral_mono Ig.norm Ib bound
    _ = ε/2 + C * (μ i : Measure X).real T := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator Tm),integral_const,
        measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,integral_indicator Tm,integral_const]
      simp [measureReal_def, mul_comm]
    _ < ε := hi

variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem ball_harmonic_measure_boundary_weak_limit {I : Type*} {F : Filter I}
    (c : E) {R : ℝ} (R0 : 0 < R)
    (μ : Metric.ball c R → ProbabilityMeasure (frontier (Metric.ball c R)))
    (rep : ∀ (x : Metric.ball c R) (f : C(frontier (Metric.ball c R),ℝ)) (v : E → ℝ),
      SmoothDirichletTrace (Metric.ball c R) f v →
        (∫ z, f z ∂(μ x : Measure (frontier (Metric.ball c R)))) = v x)
    (p : frontier (Metric.ball c R)) (a : I → Metric.ball c R)
    (ha : Tendsto (fun i ↦ (a i:E)) F (𝓝 (p:E))) :
    Tendsto (fun i ↦ μ (a i)) F
      (𝓝 (⟨Measure.dirac p,Measure.dirac.isProbabilityMeasure⟩ :
        ProbabilityMeasure (frontier (Metric.ball c R)))) := by
  have K : IsCompact (frontier (Metric.ball c R)) := (isCompact_closedBall c R).of_isClosed_subset
    isClosed_frontier (Metric.frontier_ball_subset_sphere.trans Metric.sphere_subset_closedBall)
  letI : CompactSpace (frontier (Metric.ball c R)) := isCompact_iff_compactSpace.mp K
  apply probability_tendsto_dirac_of_vanishing_tails (fun i ↦ μ (a i)) p
  intro δ δ0
  exact ball_harmonic_measure_boundary_tail_tendsto c R0 (fun x ↦ μ x)
    (fun x ↦ (μ x).property) rep p a ha δ0

#print axioms probability_tendsto_dirac_of_vanishing_tails
#print axioms ball_harmonic_measure_boundary_weak_limit
end
end WassersteinHarmonicMapUniqueness
