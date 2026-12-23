import MathProofs.WassersteinLocalizedBarrierComparison
import MathProofs.WassersteinBoundaryMaximum

/-! The local-sign comparison for the actual variational harmonic lift
of smooth boundary data. Superharmonicity is needed only where it may
beat the smooth barrier inside the source. -/
open MeasureTheory Set Filter InnerProductSpace Metric
open scoped ContDiff InnerProductSpace Topology NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 2000000 in
theorem ambient_harmonic_localized_barrier_upper {Ω : Set E} (oΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R) (hd : 0 < d)
    {f B : E → ℝ} (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f)
    (Bs : ContDiff ℝ ∞ B)
    (bd : ∀ x ∈ frontier Ω, f x < B x)
    {c : zeroDirichletGraph Ω} (cc : AmbientHarmonicCorrection (smoothAmbientGraph fs fc) c)
    {v : E → ℝ} (vh : HarmonicOnNhd v Ω)
    (ve : v =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift (smoothAmbientGraph fs fc) c).val.1))
    (loc : ∀ x ∈ Ω, B x < v x → Δ B x ≤ 0) :
    ∀ x ∈ Ω, v x ≤ B x := by
  let V : Set E := Ω ∪ {x | f x < B x}
  let U := V ∩ ball (0:E) (R+1)
  have cl : closure Ω ⊆ closedBall 0 R := closure_minimal sub isClosed_closedBall
  have cu : closure Ω ⊆ U := by
    intro x hx
    refine ⟨?_, closedBall_subset_ball (by linarith) (cl hx)⟩
    by_cases j : x ∈ Ω
    · exact Or.inl j
    · exact Or.inr (bd x (by rw [frontier,oΩ.interior_eq]; exact ⟨hx,j⟩))
  have Ou : IsOpen U := (oΩ.union (isOpen_lt fs.continuous Bs.continuous)).inter isOpen_ball
  have bu : Bornology.IsBounded U := Metric.isBounded_ball.subset inter_subset_right
  obtain ⟨χ,χs,χc,χn,χ1,χu⟩ :=
    smooth_cutoff_for_closed_subset_bounded_open Ou bu isClosed_closure cu
  let w : E → ℝ := fun x ↦ χ x * (B x - f x)
  have ws : ContDiff ℝ ∞ w := χs.mul (Bs.sub fs)
  have wc : HasCompactSupport w := χc.mul_right
  let S := closure Ω ∩ {x | B x ≤ f x}
  have sclosed : IsClosed S := isClosed_closure.inter (isClosed_le Bs.continuous fs.continuous)
  have sinside : S ⊆ Ω := by
    intro x hx
    by_contra hn
    exact (not_le_of_gt (bd x (by rw [frontier,oΩ.interior_eq]; exact ⟨hx.1,hn⟩))) hx.2
  have w0 : ∀ x ∉ S, 0 ≤ w x := by
    intro x hx
    by_contra! h
    have hn : χ x ≠ 0 := fun hχ ↦ by simp [w,hχ] at h
    have xm : B x < f x := by
      by_contra! n
      exact (not_lt_of_ge (mul_nonneg (χn x) (sub_nonneg.mpr n))) h
    have hu : x ∈ U := χu ▸ (show x ∈ Function.support χ from hn)
    have hΩ : x ∈ Ω := hu.1.resolve_right (not_lt_of_ge xm.le)
    exact hx ⟨subset_closure hΩ,xm.le⟩
  have wval (x : E) (hx : x ∈ Ω) : w x = B x - f x := by
    simp [w,χ1 x (subset_closure hx)]
  have wLap (x : E) (hx : x ∈ Ω) : Δ (f+w) x = Δ B x := by
    have eq : f+w =ᶠ[𝓝 x] B := (show ∀ᶠ y in 𝓝 x, y ∈ Ω from oΩ.mem_nhds hx).mono (fun y hy ↦ by
      change f y + w y = B y
      rw [wval y hy]
      ring)
    exact (laplacian_congr_nhds eq).eq_of_nhds
  let u := smoothAmbientGraph fs fc
  have uf : (⇑u.val.1) =ᵐ[ℒ] f := (smooth_test_l2 fs fc).coeFn_toLp
  have ug : (⇑u.val.2) =ᵐ[ℒ] gradient f := (smooth_gradient_l2 fs fc).coeFn_toLp
  have hh (b : zeroDirichletGraph Ω) :
      (∫ x : E, inner ℝ (c.val.2 x) (b.val.2 x)) =
        -(∫ x : E, inner ℝ (gradient f x) (b.val.2 x)) := by
    have J : inner ℝ c.val.2 b.val.2 = -inner ℝ u.val.2 b.val.2 := by
      have H := cc b
      change inner ℝ (u.val.2 + c.val.2) b.val.2 = 0 at H
      rw [inner_add_left] at H
      linarith
    rw [L2.inner_def,L2.inner_def] at J
    exact J.trans (congrArg Neg.neg (integral_congr_ae (ug.mono fun x hx ↦ congrArg (fun t ↦ inner ℝ t (b.val.2 x)) hx)))
  have eu := ae_mono (Measure.restrict_le_self (s := Ω)) uf
  have eadd := ae_mono (Measure.restrict_le_self (s := Ω)) (Lp.coeFn_add u.val.1 c.val.1)
  have lv : ∀ᵐ x ∂(ℒ).restrict Ω, v x = f x + c.val.1 x := by
    filter_upwards [ve,eu,eadd] with x v0 f0 a0
    change v x = (u.val.1+c.val.1) x at v0
    change (u.val.1+c.val.1) x = u.val.1 x+c.val.1 x at a0
    rw [v0,a0,f0]
  have ls : ∀ᵐ x ∂ℒ, w x < c.val.1 x → Δ (f+w) x ≤ 0 := by
    apply ae_of_ae_restrict_of_ae_restrict_compl Ω
    · filter_upwards [lv,ae_restrict_mem oΩ.measurableSet] with x e hx h
      rw [wLap x hx]
      exact loc x hx (by linarith [wval x hx])
    · filter_upwards [(zeroDirichletGraph_zero_outside oΩ.measurableSet c).1,
        ae_restrict_mem oΩ.measurableSet.compl] with x z hx h
      exact False.elim (not_lt_of_ge (w0 x (fun j ↦ hx (sinside j))) (z ▸ h))
  have ac := dirichlet_localized_barrier_comparison hR sub hd c fs fc ws wc sclosed sinside w0 hh ls
  have vc : ContinuousOn v Ω := fun x hx ↦ (vh x hx).1.continuousAt.continuousWithinAt
  have ae : (fun x ↦ min (v x) (B x)) =ᵐ[(ℒ).restrict Ω] v := by
    filter_upwards [lv,ae_mono (Measure.restrict_le_self (s:=Ω)) ac,
      ae_restrict_mem oΩ.measurableSet] with x e h hx
    apply min_eq_left
    linarith [wval x hx]
  have H := Measure.eqOn_open_of_ae_eq ae oΩ (vc.inf' Bs.continuous.continuousOn) vc
  exact fun x hx ↦ min_eq_left_iff.mp (H hx)

#print axioms ambient_harmonic_localized_barrier_upper
end
end WassersteinHarmonicMapUniqueness
