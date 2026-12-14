import MathProofs.WassersteinBallSurfaceVerified
import MathProofs.WassersteinLocalClassicalGradient

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 750000
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem graph_classical_gradient_ae {Ω : Set E} (oΩ : IsOpen Ω)
    (a : zeroDirichletGraph (Set.univ : Set E))
    {u : E → ℝ} (ud : ContDiffOn ℝ 1 u Ω)
    (ue : u =ᵐ[(ℒ).restrict Ω] (⇑a.val.1)) :
    gradient u =ᵐ[(ℒ).restrict Ω] (⇑a.val.2) := by
  have Z (i : Fin d) :
      (fun x ↦ fderiv ℝ u x (EuclideanSpace.single i 1)) =ᵐ[(ℒ).restrict Ω]
        directionGrad (⇑a.val.2) (EuclideanSpace.single i 1) := by
    let v : E := EuclideanSpace.single i 1
    have g := (Lp.memLp a.val.2).inner_const (𝕜:=ℝ) v
    have weak : weakDirectionalDerivative ℒ Ω v (⇑a.val.1) (directionGrad (⇑a.val.2) v) := by
      intro ψ ps pc _
      exact dirichletGraph_actual_weak_gradient a v ψ ps pc (subset_univ _)
    exact weakDirectionalDerivative_eq_local_classical oΩ ud ue (g.locallyIntegrable (by norm_num)) v weak
  filter_upwards [ae_all_iff.mpr Z] with x hx
  ext i
  have eq := hx i
  change fderiv ℝ u x (EuclideanSpace.single i 1) =
    inner ℝ (a.val.2 x) (EuclideanSpace.single i 1) at eq
  rw [← gradient_inner_eq_fderiv,EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_right] at eq
  simpa using eq

/-- The radial/continuous Dirichlet solution for smooth ambient boundary data is
the actual variational harmonic replacement. The identity in the true H¹
graph yields finite classical gradient energy and its exact square defect. -/
theorem ball_smooth_lift_variational_realization (a : E) {r : ℝ} (r0 : 0 < r) (hd : 0 < d)
    {f u : E → ℝ} (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f)
    (uc : ContinuousOn u (Metric.closedBall a r))
    (um : HasInteriorRadialMean (Metric.ball a r) u)
    (ub : EqOn u f (frontier (Metric.ball a r))) :
    let Ω := Metric.ball a r
    ∃ c : zeroDirichletGraph Ω,
      AmbientHarmonicCorrection (smoothAmbientGraph fs fc) c ∧ HarmonicOnNhd u Ω ∧
      u =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift (smoothAmbientGraph fs fc) c).val.1) ∧
      gradient u =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift (smoothAmbientGraph fs fc) c).val.2) ∧
      MemLp (gradient u) 2 ((ℒ).restrict Ω) ∧
      ∀ b : zeroDirichletGraph Ω,
        ‖(smoothAmbientGraph fs fc).val.2+b.val.2‖^2 =
        ‖(smoothAmbientGraph fs fc).val.2+c.val.2‖^2+‖b.val.2-c.val.2‖^2 := by
  let Ω := Metric.ball a r
  let B := frontier Ω
  let K := Metric.closedBall a r
  let w := smoothAmbientGraph fs fc
  have bs : Ω ⊆ Metric.closedBall 0 (‖a‖ + r) := by
    intro z hz
    have hz' : dist z a < r := hz
    change dist z 0 ≤ _
    apply (dist_triangle z a (0:E)).trans
    rw [dist_zero_right]
    linarith
  obtain ⟨c,cz,cV⟩ := euclidean_harmonic_correction (by positivity : 0 ≤ ‖a‖+r) bs hd w.val.2
  have cc : AmbientHarmonicCorrection w c := fun b ↦ by simpa only [L2.inner_def] using cz b
  obtain ⟨v,vh,ve,_⟩ := ambient_harmonic_correction_classical Metric.isOpen_ball cc
  obtain ⟨μ,μc,rep,_,_⟩ := ball_harmonic_measure_exists_with_surface_law a r0 hd
  have KB : IsCompact B := (isCompact_closedBall a r).of_isClosed_subset
    isClosed_frontier (Metric.frontier_ball_subset_sphere.trans Metric.sphere_subset_closedBall)
  letI : CompactSpace B := isCompact_iff_compactSpace.mp KB
  let g : C(B,ℝ) := ⟨fun z ↦ f z, fs.continuous.comp continuous_subtype_val⟩
  let g' := BoundedContinuousFunction.mkOfCompact g
  obtain ⟨z,zc,zm,zi,zb⟩ := ball_harmonic_dirichlet_solution a r0 hd μ μc rep g'
  have B0 : B.Nonempty := by
    let x : Ω := ⟨a,Metric.mem_ball_self r0⟩
    have ene : ((μ x : Measure B) univ) ≠ 0 := by simp
    obtain ⟨b,_⟩ := nonempty_of_measure_ne_zero ene
    exact ⟨b,b.property⟩
  have U : EqOn u z (closure Ω) := by
    apply radial_boundary_uniqueness Metric.isOpen_ball ((convex_ball a r).isPreconnected)
      (by simpa only [Ω,closure_ball a r0.ne'] using isCompact_closedBall a r) B0
      (by simpa only [Ω,closure_ball a r0.ne'] using uc)
      (by simpa only [Ω,closure_ball a r0.ne'] using zc) um zm
    intro y hy
    exact (ub hy).trans (zb ⟨y,hy⟩).symm
  have D : SmoothDirichletTrace Ω g v := ⟨f,fs,fc,c,fun _ ↦ rfl,cc,vh,ve⟩
  have UV : EqOn u v Ω := by
    intro y hy
    let x : Ω := ⟨y,hy⟩
    exact (U (subset_closure hy)).trans ((zi x).trans (rep x g v D))
  have UH : HarmonicOnNhd u Ω := by
    intro x hx
    exact (harmonicAt_congr_nhds (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx)
      fun y hy ↦ UV hy)).mpr (vh x hx)
  have uV : u =ᵐ[(ℒ).restrict Ω] v := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact UV hx
  have UE : u =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift w c).val.1) := uV.trans ve
  have ud : ContDiffOn ℝ 1 u Ω := fun x hx ↦
    ((UH x hx).1.of_le (by norm_num)).contDiffWithinAt
  have UG := graph_classical_gradient_ae Metric.isOpen_ball (ambientCorrectedLift w c) ud UE
  exact ⟨c,cc,UH,UE,UG,(memLp_congr_ae UG).mpr
      ((Lp.memLp (ambientCorrectedLift w c).val.2).mono_measure Measure.restrict_le_self),cV⟩

/-- Since both zero-Dirichlet corrections vanish outside the source, the
global graph Pythagorean identity is exactly the local energy defect. -/
theorem graph_gradient_defect_restrict {Ω : Set E} (oΩ : IsOpen Ω)
    (G : Lp E 2 ℒ) (a b : zeroDirichletGraph Ω)
    (h : ‖G+b.val.2‖^2 = ‖G+a.val.2‖^2+‖b.val.2-a.val.2‖^2) :
    (∫ x in Ω, ‖(G+b.val.2) x‖^2) =
      (∫ x in Ω, ‖(G+a.val.2) x‖^2) + ‖b.val.2-a.val.2‖^2 := by
  let A := G+a.val.2
  let B := G+b.val.2
  have V (w : Lp E 2 ℒ) : ‖w‖^2 = ∫ x, ‖w x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_self_eq_norm_sq _)
  have C (t : zeroDirichletGraph Ω) :
      (∫ x in Ωᶜ, ‖(G+t.val.2) x‖^2) = ∫ x in Ωᶜ, ‖G x‖^2 := by
    apply integral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self (Lp.coeFn_add G t.val.2),
      (zeroDirichletGraph_zero_outside oΩ.measurableSet t).2] with x e z
    rw [e]
    change ‖G x + t.val.2 x‖^2 = ‖G x‖^2
    rw [z,add_zero]
  have F (t : zeroDirichletGraph Ω) : ‖G+t.val.2‖^2 =
      (∫ x in Ω, ‖(G+t.val.2) x‖^2)+(∫ x in Ωᶜ, ‖G x‖^2) := by
    rw [V,← integral_add_compl oΩ.measurableSet
      ((Lp.memLp (G+t.val.2)).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)), C t]
  rw [F b,F a] at h
  linarith

/-- A harmonic correction has no cross term with an actual zero-boundary
perturbation, with the integration restricted to the source. -/
theorem corrected_gradient_orthogonal_restrict {Ω : Set E} (oΩ : IsOpen Ω)
    {a : zeroDirichletGraph (Set.univ : Set E)}
    {c : zeroDirichletGraph Ω} (hc : AmbientHarmonicCorrection a c)
    {u : E → ℝ} (he : gradient u =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift a c).val.2))
    (b : zeroDirichletGraph Ω) :
    (∫ x in Ω, inner ℝ (gradient u x) (b.val.2 x)) = 0 := by
  have hz : ∀ᵐ x ∂ℒ, x ∉ Ω →
      inner ℝ ((ambientCorrectedLift a c).val.2 x) (b.val.2 x) = 0 := by
    apply (ae_restrict_iff' oΩ.measurableSet.compl).mp
    exact (zeroDirichletGraph_zero_outside oΩ.measurableSet b).2.mono fun x hx ↦ by
      rw [hx,inner_zero_right]
  rw [integral_congr_ae (he.mono (fun x h ↦ congrArg (fun g : E ↦ inner ℝ g (b.val.2 x)) h)),
    setIntegral_eq_integral_of_ae_compl_eq_zero hz, ← L2.inner_def]
  exact hc b

#print axioms corrected_gradient_orthogonal_restrict
#print axioms graph_gradient_defect_restrict
#print axioms graph_classical_gradient_ae
#print axioms ball_smooth_lift_variational_realization
end
end WassersteinHarmonicMapUniqueness
