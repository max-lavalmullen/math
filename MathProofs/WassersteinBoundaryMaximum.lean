import MathProofs.WassersteinBoundaryBarrier
import MathProofs.WassersteinHarmonicCorrectionLocality
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! The actual Sobolev harmonic replacement obeys bounds on the physical
boundary, even when the supplied smooth extension violates them inside. -/
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff Manifold
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem smooth_cutoff_for_closed_subset_bounded_open {U K : Set E}
    (oU : IsOpen U) (bU : Bornology.IsBounded U) (cK : IsClosed K) (sub : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x) ∧ (∀ x ∈ K, χ x = 1) ∧ Function.support χ = U := by
  obtain ⟨χ, diff, range, supp, val⟩ :=
    exists_msmooth_support_eq_eq_one_iff (𝓘(ℝ,E)) oU cK sub
  exact ⟨χ, contMDiff_iff_contDiff.mp diff, by
      change IsCompact (closure (Function.support χ))
      rw [supp]
      exact bU.isCompact_closure,
    fun x ↦ (range (mem_range_self x)).1, fun x hx ↦ (val x).mp hx, supp⟩

private theorem continuousOn_pointwise_upper_of_ae {Ω : Set E} (oΩ : IsOpen Ω)
    {v : E → ℝ} (cv : ContinuousOn v Ω) {m : ℝ}
    (hv : ∀ᵐ x ∂(ℒ).restrict Ω, v x ≤ m) : ∀ x ∈ Ω, v x ≤ m := by
  have eq : (fun x ↦ min (v x) m) =ᵐ[(ℒ).restrict Ω] v :=
    hv.mono fun _ x ↦ min_eq_left x
  have H := Measure.eqOn_open_of_ae_eq eq oΩ (cv.inf' continuousOn_const) cv
  exact fun x hx ↦ min_eq_left_iff.mp (H hx)

set_option maxHeartbeats 1500000 in
theorem ambient_harmonic_strict_boundary_upper {Ω : Set E} (oΩ : IsOpen Ω)
    {R m : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d)
    {f : E → ℝ} (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f)
    (bd : ∀ x ∈ frontier Ω, f x < m)
    {c : zeroDirichletGraph Ω} (cc : AmbientHarmonicCorrection (smoothAmbientGraph fs fc) c)
    {v : E → ℝ} (vh : HarmonicOnNhd v Ω)
    (ve : v =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift (smoothAmbientGraph fs fc) c).val.1)) :
    ∀ x ∈ Ω, v x ≤ m := by
  let V : Set E := Ω ∪ {x | f x < m}
  let U := V ∩ Metric.ball (0 : E) (R+1)
  have cl : closure Ω ⊆ Metric.closedBall 0 R := closure_minimal sub Metric.isClosed_closedBall
  have cu : closure Ω ⊆ U := by
    intro x hx
    refine ⟨?_, Metric.closedBall_subset_ball (by linarith) (cl hx)⟩
    by_cases j : x ∈ Ω
    · exact Or.inl j
    · exact Or.inr (bd x (by rw [frontier, oΩ.interior_eq]; exact ⟨hx,j⟩))
  have Ou : IsOpen U := (oΩ.union (isOpen_lt fs.continuous continuous_const)).inter Metric.isOpen_ball
  have bu : Bornology.IsBounded U :=
    Metric.isBounded_ball.subset inter_subset_right
  obtain ⟨χ,χs,χc,χn,χ1,χu⟩ :=
    smooth_cutoff_for_closed_subset_bounded_open Ou bu isClosed_closure cu
  let w : E → ℝ := fun x ↦ χ x * (m - f x)
  have ws : ContDiff ℝ ∞ w := χs.mul (contDiff_const.sub fs)
  have wc : HasCompactSupport w := χc.mul_right
  let S : Set E := closure Ω ∩ {x | m ≤ f x}
  have sclosed : IsClosed S := isClosed_closure.inter (isClosed_le continuous_const fs.continuous)
  have sinside : S ⊆ Ω := by
    intro x hx
    by_contra hn
    exact (not_le_of_gt (bd x (by rw [frontier, oΩ.interior_eq]; exact ⟨hx.1,hn⟩))) hx.2
  have w0 : ∀ x ∉ S, 0 ≤ w x := by
    intro x hx
    by_contra! h
    have hn : χ x ≠ 0 := fun hχ ↦ by simp [w,hχ] at h
    have xm : m < f x := by
      by_contra! n
      exact (not_lt_of_ge (mul_nonneg (χn x) (sub_nonneg.mpr n))) h
    have hu : x ∈ U := χu ▸ (show x ∈ Function.support χ from hn)
    have hΩ : x ∈ Ω := hu.1.resolve_right (not_lt_of_ge xm.le)
    exact hx ⟨subset_closure hΩ,xm.le⟩
  have wval (x : E) (hx : x ∈ Ω) : w x = m - f x := by
    simp [w,χ1 x (subset_closure hx)]
  have wg (x : E) (hx : x ∈ Ω) : gradient w x = -gradient f x := by
    have eq : w =ᶠ[𝓝 x] fun y ↦ m - f y :=
      (show ∀ᶠ y in 𝓝 x, y ∈ Ω from oΩ.mem_nhds hx).mono wval
    simp [gradient, eq.fderiv_eq, fderiv_const_sub]
  let u := smoothAmbientGraph fs fc
  have uf : (⇑u.val.1) =ᵐ[ℒ] f := (smooth_test_l2 fs fc).coeFn_toLp
  have ug : (⇑u.val.2) =ᵐ[ℒ] gradient f := (smooth_gradient_l2 fs fc).coeFn_toLp
  have comp (b : zeroDirichletGraph Ω) (_ : ∀ᵐ x ∂ℒ, 0 ≤ b.val.1 x) :
      (∫ x : E, inner ℝ (c.val.2 x) (b.val.2 x)) ≤
        ∫ x : E, inner ℝ (gradient w x) (b.val.2 x) := by
    have ae : ∀ᵐ x ∂ℒ, inner ℝ (gradient w x) (b.val.2 x) =
        -inner ℝ (u.val.2 x) (b.val.2 x) := by
      apply ae_of_ae_restrict_of_ae_restrict_compl Ω
      · apply (ae_restrict_iff' oΩ.measurableSet).mpr
        filter_upwards [ug] with x g hx
        rw [wg x hx, g, inner_neg_left]
      · filter_upwards [(zeroDirichletGraph_zero_outside oΩ.measurableSet b).2] with x h
        simp [h]
    have J : inner ℝ c.val.2 b.val.2 = -inner ℝ u.val.2 b.val.2 := by
      have H := cc b
      change inner ℝ (u.val.2 + c.val.2) b.val.2 = 0 at H
      rw [inner_add_left] at H
      linarith
    rw [L2.inner_def, L2.inner_def] at J
    rw [integral_congr_ae ae, integral_neg]
    exact J.le
  have ac := dirichlet_smooth_boundary_barrier_comparison hR sub hd c w ws wc sclosed sinside w0 comp
  have vc : ContinuousOn v Ω := fun x hx ↦ ((vh x hx).1.continuousAt).continuousWithinAt
  apply continuousOn_pointwise_upper_of_ae oΩ vc
  have eu := ae_mono (Measure.restrict_le_self (s := Ω)) uf
  have eadd := ae_mono (Measure.restrict_le_self (s := Ω)) (Lp.coeFn_add u.val.1 c.val.1)
  filter_upwards [ve,eu,eadd,ae_mono (Measure.restrict_le_self (s := Ω)) ac,
    ae_restrict_mem oΩ.measurableSet] with x h q j k l
  change v x = (u.val.1+c.val.1) x at h
  change (u.val.1+c.val.1) x = u.val.1 x + c.val.1 x at j
  rw [h,j,q]
  linarith [wval x l]

theorem ambient_harmonic_boundary_upper {Ω : Set E} (oΩ : IsOpen Ω)
    {R m : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d)
    {f : E → ℝ} (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f)
    (bd : ∀ x ∈ frontier Ω, f x ≤ m)
    {c : zeroDirichletGraph Ω} (cc : AmbientHarmonicCorrection (smoothAmbientGraph fs fc) c)
    {v : E → ℝ} (vh : HarmonicOnNhd v Ω)
    (ve : v =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift (smoothAmbientGraph fs fc) c).val.1)) :
    ∀ x ∈ Ω, v x ≤ m := by
  intro x hx
  by_contra! h
  let n := (m + v x) / 2
  have H := ambient_harmonic_strict_boundary_upper oΩ hR sub hd fs fc
    (m := n) (fun y hy ↦ lt_of_le_of_lt (bd y hy) (by dsimp [n]; linarith)) cc vh ve x hx
  dsimp [n] at H
  linarith

#print axioms smooth_cutoff_for_closed_subset_bounded_open
#print axioms ambient_harmonic_strict_boundary_upper
#print axioms ambient_harmonic_boundary_upper
end
end WassersteinHarmonicMapUniqueness
