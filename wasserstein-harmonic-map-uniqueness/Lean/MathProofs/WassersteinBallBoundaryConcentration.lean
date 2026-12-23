import MathProofs.WassersteinHarmonicLinearReproduction

/-! Exact second moment about a boundary point and quantitative concentration
of harmonic measure as the pole approaches that point on an open ball. -/
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 500000
variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem ball_harmonic_measure_boundary_second_moment (c : E) {R : ℝ} (R0 : 0 < R)
    (μ : Metric.ball c R → Measure (frontier (Metric.ball c R)))
    (mp : ∀ x, IsProbabilityMeasure (μ x))
    (rep : ∀ (x : Metric.ball c R) (f : C(frontier (Metric.ball c R),ℝ)) (v : E → ℝ),
      SmoothDirichletTrace (Metric.ball c R) f v → (∫ z, f z ∂μ x) = v x)
    (p : frontier (Metric.ball c R)) (x : Metric.ball c R) :
    (∫ z, ‖(z:E) - (p:E)‖ ^ 2 ∂μ x) = 2 * (R^2 - inner ℝ ((p:E)-c) ((x:E)-c)) := by
  let Ω := Metric.ball c R
  letI : IsProbabilityMeasure (μ x) := mp x
  have sphere (z : frontier Ω) : ‖(z:E)-c‖ = R := by
    have e := Metric.frontier_ball_subset_sphere z.property
    exact (dist_eq_norm (z:E) c).symm.trans (show dist (z:E) c = R from e)
  have b : Ω ⊆ Metric.closedBall 0 (R+‖c‖) := by
    intro y hy
    change dist y 0 ≤ R + ‖c‖
    calc
      _ ≤ dist y c + dist c 0 := dist_triangle _ _ _
      _ ≤ R + ‖c‖ := add_le_add (le_of_lt hy) (by simp)
  have K : IsCompact (frontier Ω) := (isCompact_closedBall c R).of_isClosed_subset
    isClosed_frontier (Metric.frontier_ball_subset_sphere.trans Metric.sphere_subset_closedBall)
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp K
  let l := innerSL ℝ ((p:E)-c)
  have li : Integrable (fun z : frontier Ω ↦ l z) (μ x) :=
    (l.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have exactP := harmonic_kernel_reproduces_inner Metric.isOpen_ball b μ rep ((p:E)-c) x
  change (∫ z, l z ∂μ x) = l x at exactP
  have Id (z : frontier Ω) : ‖(z:E)-(p:E)‖^2 = 2*(R^2-(l z-l c)) := by
    rw [show (z:E)-(p:E) = -(((p:E)-c) - ((z:E)-c)) by abel, norm_neg,
      norm_sub_sq_real,sphere p,sphere z]
    rw [← l.map_sub]
    change R^2 - 2 * l ((z:E)-c) + R^2 = 2 * (R^2 - l ((z:E)-c))
    ring
  have I : (∫ z, ‖(z:E)-(p:E)‖^2 ∂μ x) = ∫ z, 2 * (R^2 - (l z - l c)) ∂μ x :=
    integral_congr_ae (ae_of_all _ Id)
  rw [I,integral_const_mul]
  congr 1
  calc
    (∫ z : frontier Ω, R^2 - (l z - l c) ∂μ x) =
        (∫ _ : frontier Ω, R^2 ∂μ x) - (∫ z : frontier Ω, l z - l c ∂μ x) := by
      have I0 : Integrable (fun z : frontier Ω ↦ l z - l c) (μ x) :=
        li.sub (integrable_const (l c))
      exact integral_sub (integrable_const (R^2)) I0
    _ = R^2 - (l x - l c) := by
      rw [integral_sub li (integrable_const (l c)),exactP]
      rw [integral_const]
      simp [measureReal_def,(mp x).measure_univ]
      rw [show μ x univ = 1 from (mp x).measure_univ, ENNReal.toReal_one, one_mul]
    _ = _ := by rw [← l.map_sub]; rfl

theorem ball_harmonic_measure_boundary_tail_le (c : E) {R : ℝ} (R0 : 0 < R)
    (μ : Metric.ball c R → Measure (frontier (Metric.ball c R)))
    (mp : ∀ x, IsProbabilityMeasure (μ x))
    (rep : ∀ (x : Metric.ball c R) (f : C(frontier (Metric.ball c R),ℝ)) (v : E → ℝ),
      SmoothDirichletTrace (Metric.ball c R) f v → (∫ z, f z ∂μ x) = v x)
    (p : frontier (Metric.ball c R)) (x : Metric.ball c R) {ε : ℝ} (ε0 : 0 < ε) :
    (μ x).real {z | ε ≤ dist (z:E) (p:E)} ≤
      2 * (R^2 - inner ℝ ((p:E)-c) ((x:E)-c)) / ε^2 := by
  have K : IsCompact (frontier (Metric.ball c R)) := (isCompact_closedBall c R).of_isClosed_subset
    isClosed_frontier (Metric.frontier_ball_subset_sphere.trans Metric.sphere_subset_closedBall)
  letI : CompactSpace (frontier (Metric.ball c R)) := isCompact_iff_compactSpace.mp K
  letI := mp x
  let f (z : frontier (Metric.ball c R)) := ‖(z:E)-(p:E)‖ ^ 2
  have fc : Continuous f := ((continuous_subtype_val.sub continuous_const).norm).pow _
  have fi : Integrable f (μ x) := fc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have nonneg (z : frontier (Metric.ball c R)) : 0 ≤ f z := sq_nonneg _
  have H := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ nonneg) fi (ε^2)
  have ident : {z : frontier (Metric.ball c R) | ε^2 ≤ f z} = {z : frontier (Metric.ball c R) | ε ≤ dist (z:E) (p:E)} := by
    ext z
    simp only [mem_setOf_eq,dist_eq_norm,f]
    exact sq_le_sq₀ ε0.le (norm_nonneg ((z:E)-(p:E)))
  change _ ≤ (∫ z, ‖(z:E)-(p:E)‖^2 ∂μ x) at H
  rw [ident,ball_harmonic_measure_boundary_second_moment c R0 μ mp rep p x] at H
  exact (le_div_iff₀ (sq_pos_of_pos ε0)).mpr (by simpa only [mul_comm] using H)

theorem ball_harmonic_measure_boundary_tail_tendsto {I : Type*} {F : Filter I}
    (c : E) {R : ℝ} (R0 : 0 < R)
    (μ : Metric.ball c R → Measure (frontier (Metric.ball c R)))
    (mp : ∀ x, IsProbabilityMeasure (μ x))
    (rep : ∀ (x : Metric.ball c R) (f : C(frontier (Metric.ball c R),ℝ)) (v : E → ℝ),
      SmoothDirichletTrace (Metric.ball c R) f v → (∫ z, f z ∂μ x) = v x)
    (p : frontier (Metric.ball c R)) (a : I → Metric.ball c R)
    (ha : Tendsto (fun i ↦ (a i:E)) F (𝓝 (p:E))) {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun i ↦ (μ (a i)).real {z | ε ≤ dist (z:E) (p:E)}) F (𝓝 0) := by
  let b (x : E) := 2 * (R^2 - inner ℝ ((p:E)-c) (x-c)) / ε^2
  have cp : Continuous b := by dsimp [b]; fun_prop
  have ep : b p = 0 := by
    dsimp [b]
    have sp := Metric.frontier_ball_subset_sphere p.property
    have np : ‖(p:E)-c‖ = R := (dist_eq_norm _ _).symm.trans
      (show dist (p:E) c = R from sp)
    rw [real_inner_self_eq_norm_sq,np,sub_self,mul_zero,zero_div]
  have h := (cp.continuousAt (x := (p:E))).tendsto.comp ha
  rw [ep] at h
  exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
    (fun i ↦ ball_harmonic_measure_boundary_tail_le c R0 μ mp rep p (a i) ε0) h

#print axioms ball_harmonic_measure_boundary_second_moment
#print axioms ball_harmonic_measure_boundary_tail_le
#print axioms ball_harmonic_measure_boundary_tail_tendsto
end
end WassersteinHarmonicMapUniqueness
