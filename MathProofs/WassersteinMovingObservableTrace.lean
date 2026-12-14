import MathProofs.WassersteinBoundaryToMetricTrace
import MathProofs.WassersteinPhaseVariableObservable

/-! A source-dependent smooth phase observable has the expected value at a
metric inward endpoint. Source motion is controlled uniformly over the
target, and transport convergence controls the remaining frozen slice. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric ContinuousLinearMap
open scoped ENNReal ContDiff Topology BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1000000
variable {d q : ℕ}
local notation "P" => Phase d q
local notation "X" => Coord d
local notation "Y" => Coord q
local notation "E" => SourceEuclidean d
local notation "T" => (phaseCoordinatesToEuclidean d)

theorem wassersteinSquared_tendsto_integral_moving_compact {J : Type*} {l : Filter J}
    {x : J → X} {x₀ : X} (hx : Tendsto x l (𝓝 x₀))
    (a : J → Measure Y) (b : Measure Y)
    [pa : ∀ j, IsProbabilityMeasure (a j)] [pb : IsProbabilityMeasure b]
    (h : Tendsto (fun j ↦ wassersteinSquared (a j) b) l (𝓝 0))
    {A : P → ℝ} (as : Continuous A) (ac : HasCompactSupport A) :
    Tendsto (fun j ↦ ∫ y, A (x j,y) ∂a j) l (𝓝 (∫ y, A (x₀,y) ∂b)) := by
  obtain ⟨M,hM⟩ := as.bounded_above_of_compact_support ac
  let F : BoundedContinuousFunction Y ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun y ↦ A (x₀,y),as.comp (continuous_const.prodMk continuous_id)⟩ (M+M)
      (fun y z ↦ (dist_le_norm_add_norm _ _).trans (add_le_add (hM _) (hM _)))
  have L : Tendsto (fun j ↦ ∫ y, A (x₀,y) ∂a j) l (𝓝 (∫ y, A (x₀,y) ∂b)) :=
    wassersteinSquared_tendsto_integral_bounded a b h F
  have eq : Tendsto
      (fun j ↦ (∫ y, A (x j,y) ∂a j) - (∫ y, A (x₀,y) ∂a j)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε eε
    obtain ⟨δ,dδ,hδ⟩ := Metric.uniformContinuous_iff.mp (ac.uniformContinuous_of_continuous as)
      (ε/2) (half_pos eε)
    filter_upwards [Metric.tendsto_nhds.mp hx δ dδ] with j hj
    letI := pa j
    have il (z : X) : Integrable (fun y ↦ A (z,y)) (a j) :=
      Integrable.of_bound (as.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        M (Eventually.of_forall fun y ↦ hM (z,y))
    have bb (y : Y) : ‖A (x j,y)-A (x₀,y)‖ ≤ ε/2 := by
      have pp : dist ((x j,y) : P) (x₀,y) < δ := by
        rw [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg : 0 ≤ dist (x j) x₀)]
        exact hj
      exact (by simpa only [dist_eq_norm] using (hδ pp).le)
    change dist ((∫ y, A (x j,y) ∂a j) - (∫ y, A (x₀,y) ∂a j)) 0 < ε
    rw [dist_zero_right,← integral_sub (il (x j)) (il x₀)]
    have ih : ‖∫ y, A (x j,y)-A (x₀,y) ∂a j‖ ≤ ε/2 := by
      simpa [measureReal_def] using
        (norm_integral_le_of_norm_le_const (μ:=a j) (ae_of_all _ bb))
    exact ih.trans_lt (half_lt_self eε)
  have R := eq.add L
  change Tendsto (fun j ↦ (∫ y, A (x j,y) ∂a j) - (∫ y, A (x₀,y) ∂a j) +
    (∫ y, A (x₀,y) ∂a j)) l (𝓝 (0+(∫ y, A (x₀,y) ∂b))) at R
  simpa only [sub_add_cancel,zero_add] using R

theorem phase_equal_chart_endpoints_zero_variable_approach
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {C : Z × ℝ → E} {g : Z → ℝ} {B : Set Z} {s : ℝ} {e : E}
    (line : ∀ x t, C (x,t) = C (x,0)+t • e)
    {κ η : Kernel X Y} {a : Z → Measure Y} (pa : ∀ x, IsProbabilityMeasure (a x))
    (ta : PhaseChartTransportTrace μ B s C g κ a)
    (tb : PhaseChartTransportTrace μ B s C g η a)
    {A : P → ℝ} (as : Continuous A) (ac : HasCompactSupport A) :
    ∀ᵐ x ∂μ.restrict B, ∃ u : ℝ → ℝ,
      u =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 s)] (fun t ↦
        phaseVariableMoment κ A ((T).symm (C (x,t+g x))) -
        phaseVariableMoment η A ((T).symm (C (x,t+g x)))) ∧
      Tendsto u (𝓝[Ioc 0 s] 0) (𝓝 0) := by
  filter_upwards [ta,tb] with z ⟨α,pα,eα,lα⟩ ⟨β,pβ,eβ,lβ⟩
  letI : IsProbabilityMeasure (a z) := pa z
  letI : ∀ t, IsProbabilityMeasure (α t) := pα
  letI : ∀ t, IsProbabilityMeasure (β t) := pβ
  let x (t : ℝ) := (T).symm (C (z,t+g z))
  have cs : Continuous x := by
    rw [show x = (fun t : ℝ ↦ (T).symm (C (z,0)+(t+g z) • e)) from
      funext (fun t ↦ congrArg (T).symm (line z (t+g z)))]
    exact (T).symm.continuous.comp (by fun_prop)
  have xc : Tendsto x (𝓝[Ioc 0 s] 0) (𝓝 (x 0)) := cs.continuousAt.continuousWithinAt
  refine ⟨fun t ↦ (∫ y, A (x t,y) ∂α t) - (∫ y, A (x t,y) ∂β t),?_,?_⟩
  · filter_upwards [eα,eβ] with t ea eb
    change (∫ y, A (x t,y) ∂α t) - (∫ y, A (x t,y) ∂β t) = _
    rw [ea,eb]
    rfl
  · let c : ℝ := ∫ y, A (x 0,y) ∂a z
    have LA : Tendsto (fun t ↦ ∫ y, A (x t,y) ∂α t) (𝓝[Ioc 0 s] 0) (𝓝 c) :=
      wassersteinSquared_tendsto_integral_moving_compact xc α (a z) lα as ac
    have LB : Tendsto (fun t ↦ ∫ y, A (x t,y) ∂β t) (𝓝[Ioc 0 s] 0) (𝓝 c) :=
      wassersteinSquared_tendsto_integral_moving_compact xc β (a z) lβ as ac
    have L := LA.sub LB
    have zz : c-c = 0 := sub_self c
    rw [zz] at L
    exact L

#print axioms wassersteinSquared_tendsto_integral_moving_compact
#print axioms phase_equal_chart_endpoints_zero_variable_approach
end
end WassersteinHarmonicMapUniqueness
