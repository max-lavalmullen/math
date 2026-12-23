import MathProofs.WassersteinBallDisjointBumps
import MathProofs.WassersteinBallSmoothLiftEnergy
import MathProofs.WassersteinSingularLabelExact

open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 650000
local notation "E" => SourceEuclidean 2
local notation "Ω" => (Metric.ball (0:E) 1)
local notation "K" => (Metric.closedBall (0:E) 1)
local notation "ℒ" => (volume : Measure E)

structure SingularDiskScalarPair where
  u : E → ℝ
  v : E → ℝ
  ru : Measurable u
  rv : Measurable v
  cu : ContinuousOn u K
  cv : ContinuousOn v K
  hu : HarmonicOnNhd u Ω
  hv : HarmonicOnNhd v Ω
  gu : MemLp (gradient u) 2 ((ℒ).restrict Ω)
  gv : MemLp (gradient v) 2 ((ℒ).restrict Ω)
  uorth : ∀ b : zeroDirichletGraph Ω, (∫ x in Ω, inner ℝ (gradient u x) (b.val.2 x)) = 0
  vorth : ∀ b : zeroDirichletGraph Ω, (∫ x in Ω, inner ℝ (gradient v x) (b.val.2 x)) = 0
  bounded : ∀ x, u x ∈ Icc (0:ℝ) 1 ∧ v x ∈ Icc (0:ℝ) 1
  positive : ∀ x ∈ Ω, 0 < u x ∧ 0 < v x
  axes : ∀ x ∈ frontier Ω, u x = 0 ∨ v x = 0

theorem singular_disk_scalar_pair_exists : Nonempty SingularDiskScalarPair := by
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
  obtain ⟨f,g,u,v,fs,gs,fc,gc,_,_,fg,uc,vc,ur,vr,pos,ub,vb⟩ :=
    ball_disjoint_smooth_bumps_positive_harmonic_lifts (0:E) (by norm_num : 0 < (1:ℝ))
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
    corrected_gradient_orthogonal_restrict Metric.isOpen_ball hvCorr vEq,?_,?_,?_⟩⟩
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

def SingularDiskScalarPair.law (p : SingularDiskScalarPair) (neg : Bool) (x : E) :
    Measure (Coord 2) := antipodalLaw (signedAtom (p.u x) (if neg then -p.v x else p.v x))

theorem SingularDiskScalarPair.shared_boundary (p : SingularDiskScalarPair) :
    EqOn (p.law false) (p.law true) (frontier Ω) := by
  intro x hx
  exact antipodalSigns_same_on_axes _ _ (p.axes x hx)

theorem SingularDiskScalarPair.distinct_interior (p : SingularDiskScalarPair) {x : E} (hx : x ∈ Ω) :
    p.law false x ≠ p.law true x := antipodalSigns_distinct_interior (p.positive x hx).1 (p.positive x hx).2

theorem SingularDiskScalarPair.law_dist_exact (p : SingularDiskScalarPair) (neg : Bool) (x y : E) :
    wassersteinSquared (p.law neg x) (p.law neg y) =
      ENNReal.ofReal ((p.u x-p.u y)^2+(p.v x-p.v y)^2) := by
  have ux := (p.bounded x).1.1
  have uy := (p.bounded y).1.1
  have vx := (p.bounded x).2.1
  have vy := (p.bounded y).2.1
  unfold SingularDiskScalarPair.law
  cases neg <;> rw [antipodalLaw_wasserstein_isometry_of_abs]
  · simp [signedAtom,Fin.sum_univ_two]
  · intro j
    fin_cases j <;> simp [signedAtom,abs_of_nonneg,ux,uy,vx,vy]
  · simp [signedAtom,Fin.sum_univ_two]; ring_nf
  · intro j
    fin_cases j <;> simp [signedAtom,abs_of_nonneg,ux,uy,vx,vy] <;> ring

theorem SingularDiskScalarPair.trace_limit (p : SingularDiskScalarPair) (neg : Bool) {x : E}
    (hx : x ∈ frontier Ω) :
    Tendsto (fun y ↦ wassersteinSquared (p.law neg y) (p.law false x)) (𝓝[K] x) (𝓝 0) := by
  have eq : p.law false x = p.law neg x := by cases neg <;> simp [p.shared_boundary hx]
  simp_rw [eq, p.law_dist_exact]
  have xK : x ∈ K := Metric.sphere_subset_closedBall (Metric.frontier_ball_subset_sphere hx)
  have U := ((p.cu x xK).sub_const (p.u x)).pow 2
  have V := ((p.cv x xK).sub_const (p.v x)).pow 2
  simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto _).comp (U.add V)

theorem SingularDiskScalarPair.interior_label_second (p : SingularDiskScalarPair) {x : E} (hx : x ∈ Ω) :
    (∫ y,(mixtureLabel (p.law false x) (p.law true x) y)^2
      ∂equalMixture (p.law false x) (p.law true x)) = 1/2 :=
  signed_antipodal_label_second (p.positive x hx).1 (p.positive x hx).2

def diskTargetAxes : Set (Coord 2) := {y | y (0:Fin 2) = 0 ∨ y (1:Fin 2) = 0}

theorem diskTargetAxes_measurable : MeasurableSet diskTargetAxes :=
  ((isClosed_eq (continuous_apply (0:Fin 2)) continuous_const).union
    (isClosed_eq (continuous_apply (1:Fin 2)) continuous_const)).measurableSet

theorem SingularDiskScalarPair.law_is_singular (p : SingularDiskScalarPair)
    (neg : Bool) (x : E) : p.law neg x ⟂ₘ volume := by
  let a := signedAtom (p.u x) (if neg then -p.v x else p.v x)
  let S : Set (Coord 2) := {a,-a}
  have hS : MeasurableSet S := (measurableSet_singleton (-a)).insert a
  have Z : (volume : Measure (Coord 2)) S = 0 := by
    change volume ({a} ∪ {-a}) = 0
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  refine ⟨Sᶜ,hS.compl,?_,by simpa using Z⟩
  exact (antipodalLaw_supported hS (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (mem_singleton _))).2

theorem SingularDiskScalarPair.axes_mass_boundary_interior (p : SingularDiskScalarPair)
    (neg : Bool) {x y : E} (hx : x ∈ frontier Ω) (hy : y ∈ Ω) :
    p.law false x diskTargetAxes = 1 ∧ p.law neg y diskTargetAxes = 0 := by
  have hx' := p.axes x hx
  have U := (p.positive y hy).1.ne'
  have V := (p.positive y hy).2.ne'
  have A : signedAtom (p.u x) (p.v x) ∈ diskTargetAxes := by simpa [diskTargetAxes,signedAtom] using hx'
  have B : -signedAtom (p.u x) (p.v x) ∈ diskTargetAxes := by simpa [diskTargetAxes,signedAtom] using hx'
  constructor
  · change antipodalLaw (signedAtom (p.u x) (p.v x)) diskTargetAxes = 1
    rw [antipodalLaw,Measure.smul_apply,Measure.add_apply,
      Measure.dirac_apply_of_mem A,Measure.dirac_apply_of_mem B,smul_eq_mul]
    rw [← two_mul,mul_one,div_eq_mul_inv,one_mul,ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  · cases neg <;> simp [SingularDiskScalarPair.law,antipodalLaw,Measure.smul_apply,
      Measure.add_apply,Measure.dirac_apply,diskTargetAxes,signedAtom,U,V]

#print axioms SingularDiskScalarPair.law_is_singular
#print axioms SingularDiskScalarPair.axes_mass_boundary_interior
#print axioms singular_disk_scalar_pair_exists
#print axioms SingularDiskScalarPair.shared_boundary
#print axioms SingularDiskScalarPair.distinct_interior
#print axioms SingularDiskScalarPair.law_dist_exact
#print axioms SingularDiskScalarPair.trace_limit
#print axioms SingularDiskScalarPair.interior_label_second
end
end WassersteinHarmonicMapUniqueness
