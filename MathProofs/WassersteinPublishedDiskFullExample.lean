import MathProofs.WassersteinSingularDiskMetricEndpoint

/-! Statement-correspondence companion for the published singular disk:
closed disjoint supports of the smooth prescribed scalar bumps, both
actual metric minimizers, and the precise nonvanishing label. -/
open MeasureTheory Set Filter ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1100000
section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem ball_closed_support_disjoint_smooth_bumps_harmonic_lifts (a : E) {r : ℝ}
    (r0 : 0 < r) (hd : 0 < d) (p q : frontier (Metric.ball a r)) (pq : p ≠ q) :
    let Ω := Metric.ball a r
    ∃ (f g u v : E → ℝ), ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      HasCompactSupport f ∧ HasCompactSupport g ∧ f p = 1 ∧ g q = 1 ∧
      Disjoint (tsupport f) (tsupport g) ∧
      (∀ z, f z ∈ Icc (0:ℝ) 1 ∧ g z ∈ Icc (0:ℝ) 1 ∧ f z * g z = 0) ∧
      ContinuousOn u (Metric.closedBall a r) ∧ ContinuousOn v (Metric.closedBall a r) ∧
      HasInteriorRadialMean Ω u ∧ HasInteriorRadialMean Ω v ∧
      (∀ z ∈ Ω, u z ∈ Ioc (0:ℝ) 1 ∧ v z ∈ Ioc (0:ℝ) 1) ∧
      EqOn u f (frontier Ω) ∧ EqOn v g (frontier Ω) := by
  let Ω := Metric.ball a r
  let B := frontier Ω
  let D := dist (p:E) (q:E)
  have D0 : 0 < D := dist_pos.mpr (fun e ↦ pq (Subtype.ext e))
  let f : ContDiffBump (p:E) := ⟨D/8,D/4,by positivity,by linarith⟩
  let g : ContDiffBump (q:E) := ⟨D/8,D/4,by positivity,by linarith⟩
  have fp : f p = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [f]; positivity))
  have gq : g q = 1 := g.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [g]; positivity))
  have hclosed : Disjoint (tsupport (⇑f)) (tsupport (⇑g)) := by
    refine disjoint_left.2 ?_
    intro z hf hg
    have F' : z ∈ Metric.closedBall (p:E) (D/4) := by
      change z ∈ closure (Function.support (⇑f)) at hf
      rw [f.support_eq] at hf
      exact Metric.closure_ball_subset_closedBall hf
    have G' : z ∈ Metric.closedBall (q:E) (D/4) := by
      change z ∈ closure (Function.support (⇑g)) at hg
      rw [g.support_eq] at hg
      exact Metric.closure_ball_subset_closedBall hg
    have T := dist_triangle (p:E) z (q:E)
    rw [dist_comm (p:E) z] at T
    change D ≤ _ at T
    have F0 : dist z (p:E) ≤ D/4 := F'
    have G0 : dist z (q:E) ≤ D/4 := G'
    linarith [F0,G0]
  have dis (z : E) : f z * g z = 0 := by
    by_contra! H
    have F : z ∈ Function.support (⇑f) := fun h ↦ H (by simp [h])
    have G : z ∈ Function.support (⇑g) := fun h ↦ H (by simp [h])
    rw [f.support_eq] at F
    rw [g.support_eq] at G
    have F' : dist z (p:E) < D/4 := F
    have G' : dist z (q:E) < D/4 := G
    have T := dist_triangle (p:E) z (q:E)
    rw [dist_comm (p:E) z] at T
    change D ≤ _ at T
    linarith
  obtain ⟨μ,μc,rep,_,_⟩ := ball_harmonic_measure_exists_with_surface_law a r0 hd
  have K : IsCompact B := (isCompact_closedBall a r).of_isClosed_subset isClosed_frontier
    (Metric.frontier_ball_subset_sphere.trans Metric.sphere_subset_closedBall)
  letI : CompactSpace B := isCompact_iff_compactSpace.mp K
  let F : BoundedContinuousFunction B ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun z ↦ f z,f.continuous.comp continuous_subtype_val⟩
  let G : BoundedContinuousFunction B ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun z ↦ g z,g.continuous.comp continuous_subtype_val⟩
  obtain ⟨u,uc,um,ui,ub⟩ := ball_harmonic_dirichlet_solution a r0 hd μ μc rep F
  obtain ⟨v,vc,vm,vi,vb⟩ := ball_harmonic_dirichlet_solution a r0 hd μ μc rep G
  have posF (x : Ω) := ball_nonzero_nonneg_boundary_integral_pos a r0 hd μ μc rep F
    (fun z ↦ f.nonneg' z) (show 0 < F p by change 0 < f p; rw [fp]; exact zero_lt_one) x
  have posG (x : Ω) := ball_nonzero_nonneg_boundary_integral_pos a r0 hd μ μc rep G
    (fun z ↦ g.nonneg' z) (show 0 < G q by change 0 < g q; rw [gq]; exact zero_lt_one) x
  have integr (h : BoundedContinuousFunction B ℝ) (x : Ω) :
      Integrable (⇑h) (μ x : Measure B) :=
    Integrable.of_bound h.continuous.aestronglyMeasurable ‖h‖ (ae_of_all _ h.norm_coe_le_norm)
  have le1 (h : BoundedContinuousFunction B ℝ) (h1 : ∀ z, h z ≤ 1) (x : Ω) :
      (∫ z, h z ∂(μ x : Measure B)) ≤ 1 := by
    calc
      _ ≤ ∫ _ : B, (1:ℝ) ∂(μ x : Measure B) :=
        integral_mono (integr h x) (integrable_const _) h1
      _ = _ := by
        rw [integral_const,measureReal_def]
        have V : ((μ x : Measure B) univ) = 1 := (μ x).property.measure_univ
        change ((μ x : Measure B) univ).toReal • (1:ℝ) = 1
        rw [V]
        norm_num
  refine ⟨f,g,u,v,f.contDiff,g.contDiff,f.hasCompactSupport,g.hasCompactSupport,fp,gq,hclosed,
    fun z ↦ ⟨⟨f.nonneg,f.le_one⟩,⟨g.nonneg,g.le_one⟩,dis z⟩,
    uc,vc,um,vm,?_,fun z hz ↦ ub ⟨z,hz⟩,fun z hz ↦ vb ⟨z,hz⟩⟩
  intro z hz
  let x : Ω := ⟨z,hz⟩
  change u x ∈ Ioc (0:ℝ) 1 ∧ v x ∈ Ioc (0:ℝ) 1
  rw [ui x,vi x]
  exact ⟨⟨posF x,le1 F (fun _ ↦ f.le_one) x⟩,⟨posG x,le1 G (fun _ ↦ g.le_one) x⟩⟩

end

local notation "E" => SourceEuclidean 2
local notation "C" => Coord 2
local notation "Ω" => (Metric.ball (0:E) 1)
local notation "K" => (Metric.closedBall (0:E) 1)
local notation "T" => diskCoordinatesToEuclidean
local notation "D" => (T ⁻¹' Ω)

theorem singular_disk_scalar_pair_smooth_trace_exists :
    ∃ (p : SingularDiskScalarPair) (f g : E → ℝ),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      Disjoint (tsupport f) (tsupport g) ∧
      (∃ x ∈ frontier Ω, f x = 1) ∧ (∃ x ∈ frontier Ω, g x = 1) ∧
      (∀ x, f x ∈ Icc (0:ℝ) 1 ∧ g x ∈ Icc (0:ℝ) 1) ∧
      EqOn p.u f (frontier Ω) ∧ EqOn p.v g (frontier Ω) := by
  classical
  let e : E := EuclideanSpace.single (0:Fin 2) (1:ℝ)
  have e1 : ‖e‖ = 1 := by simp [e,EuclideanSpace.norm_single]
  have eS : e ∈ frontier Ω := by rw [frontier_ball _ (by norm_num),Metric.mem_sphere,dist_zero_right,e1]
  have nS : -e ∈ frontier Ω := by rw [frontier_ball _ (by norm_num),Metric.mem_sphere,dist_zero_right,norm_neg,e1]
  let p : frontier Ω := ⟨e,eS⟩
  let q : frontier Ω := ⟨-e,nS⟩
  have pq : p ≠ q := by
    intro h
    have eq : e = -e := congrArg Subtype.val h
    have h0 := congrArg (fun x : E ↦ x (0:Fin 2)) eq
    norm_num [e,EuclideanSpace.single_apply] at h0
  obtain ⟨f,g,u,v,fs,gs,fc,gc,fp,gq,separated,fg,uc,vc,ur,vr,pos,ub,vb⟩ :=
    ball_closed_support_disjoint_smooth_bumps_harmonic_lifts (0:E) (by norm_num : 0 < (1:ℝ))
      (by decide : 0 < (2:ℕ)) p q pq
  let U (x : E) := (K).piecewise u 0 x
  let V (x : E) := (K).piecewise v 0 x
  have ui (x : E) (hx : x ∈ K) : U x = u x := piecewise_eq_of_mem _ _ _ hx
  have vi (x : E) (hx : x ∈ K) : V x = v x := piecewise_eq_of_mem _ _ _ hx
  have Uc : ContinuousOn U K := uc.congr fun x hx ↦ ui x hx
  have Vc : ContinuousOn V K := vc.congr fun x hx ↦ vi x hx
  have UB : EqOn U f (frontier Ω) := fun x hx ↦
    (ui x (Metric.sphere_subset_closedBall (Metric.frontier_ball_subset_sphere hx))).trans (ub hx)
  have VB : EqOn V g (frontier Ω) := fun x hx ↦
    (vi x (Metric.sphere_subset_closedBall (Metric.frontier_ball_subset_sphere hx))).trans (vb hx)
  obtain ⟨_,huCorr,uh,_,uEq,ug,_⟩ := ball_smooth_lift_variational_realization (0:E)
    (by norm_num : (0:ℝ) < 1) (by decide : 0 < (2:ℕ)) fs fc Uc
    (ur.congr (fun x hx ↦ (ui x (Metric.ball_subset_closedBall hx)).symm)) UB
  obtain ⟨_,hvCorr,vh,_,vEq,vg,_⟩ := ball_smooth_lift_variational_realization (0:E)
    (by norm_num : (0:ℝ) < 1) (by decide : 0 < (2:ℕ)) gs gc Vc
    (vr.congr (fun x hx ↦ (vi x (Metric.ball_subset_closedBall hx)).symm)) VB
  refine ⟨⟨U,V, uc.measurable_piecewise continuousOn_const Metric.isClosed_closedBall.measurableSet,
    vc.measurable_piecewise continuousOn_const Metric.isClosed_closedBall.measurableSet,
    Uc,Vc,uh,vh,ug,vg,
    corrected_gradient_orthogonal_restrict Metric.isOpen_ball huCorr uEq,
    corrected_gradient_orthogonal_restrict Metric.isOpen_ball hvCorr vEq,?_,?_,?_⟩,
    f,g,fs,gs,separated,⟨e,eS,fp⟩,⟨-e,nS,gq⟩,fun x => ⟨(fg x).1,(fg x).2.1⟩,UB,VB⟩
  · intro x
    by_cases hx : x ∈ K
    · rw [ui x hx,vi x hx]
      by_cases h : x ∈ Ω
      · exact ⟨⟨(pos x h).1.1.le,(pos x h).1.2⟩,⟨(pos x h).2.1.le,(pos x h).2.2⟩⟩
      · have p' : x ∈ frontier Ω := by
          rw [frontier,Metric.isOpen_ball.interior_eq,closure_ball _ (by norm_num)]
          exact ⟨hx,h⟩
        rw [ub p',vb p']
        exact ⟨(fg x).1,(fg x).2.1⟩
    · simp [U,V,hx]
  · intro x hx
    rw [ui x (Metric.ball_subset_closedBall hx),vi x (Metric.ball_subset_closedBall hx)]
    exact ⟨(pos x hx).1.1,(pos x hx).2.1⟩
  · intro x hx
    rw [UB hx,VB hx]
    exact mul_eq_zero.mp (fg x).2.2

theorem published_smooth_singular_disk_full_example :
    ∃ (p : SingularDiskScalarPair) (f g : E → ℝ),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      Disjoint (tsupport f) (tsupport g) ∧
      (∃ x ∈ frontier Ω, f x = 1) ∧ (∃ x ∈ frontier Ω, g x = 1) ∧
      (∀ x, f x ∈ Icc (0:ℝ) 1 ∧ g x ∈ Icc (0:ℝ) 1) ∧
      EqOn p.u f (frontier Ω) ∧ EqOn p.v g (frontier Ω) ∧
      let L (n : Bool) := antipodalKernel (p.coordAtom n) (p.coordAtom_measurable n)
      (∀ n, BilipAETraceClass Ω unitTargetSquare p.diskProbabilityTrace (L n) ∧
        dirichletEnergy D (L n) < ⊤ ∧
        ∀ (κ : Kernel C C) [IsMarkovKernel κ],
          BilipAETraceClass Ω unitTargetSquare p.diskProbabilityTrace κ →
          dirichletEnergy D (L n) ≤ dirichletEnergy D κ) ∧
      (∀ x ∈ D, L false x ≠ L true x) ∧
      (∀ x, ¬ (p.diskProbabilityTrace x : Measure C) ≪ volume) ∧
      (∀ x ∈ Ω, (∫ y,(mixtureLabel (p.law false x) (p.law true x) y)^2
        ∂equalMixture (p.law false x) (p.law true x)) = 1/2) ∧
      (∀ x ∈ frontier Ω, ∀ y ∈ Ω, ∀ n, p.law false x diskTargetAxes = 1 ∧
        p.law n y diskTargetAxes = 0) := by
  obtain ⟨p,f,g,fS,gS,dis,fp,gq,bnd,pf,pg⟩ := singular_disk_scalar_pair_smooth_trace_exists
  refine ⟨p,f,g,fS,gS,dis,fp,gq,bnd,pf,pg,?_⟩
  exact ⟨p.both_disk_metric_minimize.1,p.both_disk_metric_minimize.2.1,
    p.both_disk_metric_minimize.2.2,fun _ h => p.interior_label_second h,
    fun _ hx _ hy n => p.axes_mass_boundary_interior n hx hy⟩

#print axioms ball_closed_support_disjoint_smooth_bumps_harmonic_lifts
#print axioms singular_disk_scalar_pair_smooth_trace_exists
#print axioms published_smooth_singular_disk_full_example
end
end WassersteinHarmonicMapUniqueness
