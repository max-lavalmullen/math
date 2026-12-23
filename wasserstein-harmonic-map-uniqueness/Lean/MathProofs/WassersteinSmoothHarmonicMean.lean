import MathProofs.WassersteinLocalizedBarrierComparison
import MathProofs.WassersteinCanonicalHarmonicLift
import MathProofs.WassersteinRadialMaximum

/-! Smooth classical harmonic functions satisfy the exact radial mean
used by the weak Dirichlet development. The proof only uses local cutoffs,
weak integration by parts and uniqueness of continuous representatives. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure InnerProductSpace
open scoped ENNReal Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 1500000 in
theorem smooth_harmonic_hasInteriorRadialMean {Ω : Set E} (oΩ : IsOpen Ω)
    {u : E → ℝ} (sm : ContDiffOn ℝ ∞ u Ω) (harm : HarmonicOnNhd u Ω) :
    HasInteriorRadialMean Ω u := by
  intro x hx r R r0 rR xR
  let m := (r+R)/2
  have m0 : 0 < m := by dsimp [m]; linarith
  have rm : r < m := by dsimp [m]; linarith
  have mR : m < R := by dsimp [m]; linarith
  let D := ball x m
  let φ : ContDiffBump x := ⟨m,R,m0,mR⟩
  let v (z : E) := φ z*u z
  have vs : ContDiff ℝ ∞ v := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ Ω
    · exact φ.contDiff.contDiffAt.mul ((sm z hz).contDiffAt (oΩ.mem_nhds hz))
    · have ho : z ∈ (tsupport (⇑φ))ᶜ := by
        rw [φ.tsupport_eq]
        exact fun h ↦ hz (xR h)
      have ev : v =ᶠ[𝓝 z] (fun _ ↦ 0) := by
        filter_upwards [isClosed_tsupport _ |>.isOpen_compl.mem_nhds ho] with a ha
        have e := image_eq_zero_of_notMem_tsupport ha
        simp [v,e]
      exact contDiffAt_const.congr_of_eventuallyEq ev
  have vc : HasCompactSupport v := φ.hasCompactSupport.mul_right
  have DD : D ⊆ Ω := (ball_subset_closedBall.trans (closedBall_subset_closedBall mR.le)).trans xR
  have ev (z : E) (hz : z ∈ D) : v =ᶠ[𝓝 z] u := by
    filter_upwards [φ.eventuallyEq_one_of_mem_ball hz] with a h
    simp [v,h]
  have eq (z : E) (hz : z ∈ D) : v z = u z := (ev z hz).eq_of_nhds
  have lap0 (z : E) (hz : z ∈ D) : Δ v z = 0 :=
    (laplacian_congr_nhds (ev z hz)).eq_of_nhds.trans ((harm z (DD hz)).2.eq_of_nhds)
  let G := smoothAmbientGraph vs vc
  have gv : (⇑G.val.1) =ᵐ[ℒ] v := (smooth_test_l2 vs vc).coeFn_toLp
  have gg : (⇑G.val.2) =ᵐ[ℒ] gradient v := (smooth_gradient_l2 vs vc).coeFn_toLp
  have t (b : zeroDirichletGraph D) :
      (∫ z in D, inner ℝ (G.val.2 z) (b.val.2 z)) = 0 := by
    let bu : zeroDirichletGraph (Set.univ : Set E) :=
      ⟨b.val,zeroDirichletGraph_mono (subset_univ _) b.property⟩
    have b0 := zeroDirichletGraph_zero_outside isOpen_ball.measurableSet b
    have z : ∀ᵐ a ∂ℒ, a ∉ D → inner ℝ (G.val.2 a) (b.val.2 a) = 0 := by
      apply (ae_restrict_iff' isOpen_ball.measurableSet.compl).mp
      exact b0.2.mono (fun a a0 ↦ by rw [a0,inner_zero_right])
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero z]
    have e : (∫ z, inner ℝ (G.val.2 z) (b.val.2 z)) =
        ∫ z, inner ℝ (gradient v z) (bu.val.2 z) :=
      integral_congr_ae (gg.mono fun z hz ↦ congrArg (fun w ↦ inner ℝ w (b.val.2 z)) hz)
    rw [e,graph_laplace_pairing bu vs vc]
    have zz : ∀ᵐ z ∂ℒ, bu.val.1 z * Δ v z = 0 := by
      apply ae_of_ae_restrict_of_ae_restrict_compl D
      · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
        rw [lap0 z hz,mul_zero]
      · filter_upwards [b0.1] with z h
        change b.val.1 z * Δ v z = 0
        rw [h,zero_mul]
    rw [integral_congr_ae zz]
    simp
  obtain ⟨w,wh,wa,wr⟩ := actual_graph_harmonic_representative isOpen_ball G t
  have ww : w =ᵐ[(ℒ).restrict D] v := wa.trans (ae_mono Measure.restrict_le_self gv)
  have co : ContinuousOn w D := fun z hz ↦ (wh z hz).1.continuousAt.continuousWithinAt
  have Eq : EqOn w u D := (Measure.eqOn_open_of_ae_eq ww isOpen_ball co vs.continuous.continuousOn).trans eq
  let r' := (r+m)/2
  have rr' : r < r' := by dsimp [r']; linarith
  have r'm : r' < m := by dsimp [r']; linarith
  have xd : x ∈ D := mem_ball_self m0
  have pr := wr x xd r r' r0 rr' (closedBall_subset_ball r'm)
  rw [Eq xd] at pr
  refine pr.trans ?_
  unfold normalizedRadialAverage
  apply integral_congr_ae
  filter_upwards [gv] with z hzv
  by_cases hz : z ∈ closedBall x r
  · have vd : z ∈ D := closedBall_subset_ball rm hz
    rw [hzv,eq z vd]
  · have e : normalizedRadialDensity (d:=d) x r z = 0 := by
      by_contra hn
      exact hz (normalizedRadialDensity_support (d:=d) r0 x hn)
    simp [e]

#print axioms smooth_harmonic_hasInteriorRadialMean
end
end WassersteinHarmonicMapUniqueness
