import MathProofs.WassersteinTangentBallGeometry
import MathProofs.WassersteinHarmonicAnnularBarrier
import MathProofs.WassersteinBoundaryLimsupMaximum

/-! Smooth-patch boundary regularity: sharp first-order growth of the positive harmonic
    solution from a quantitative tangent exterior ball. The constants may depend on the
    approximating chart; the subsequent Rellich estimate does not use these constants. -/

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
open MathProofs.WassersteinTangentBallGeometry
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem fundamentalDistanceProfile_locally_lipschitz {n : ℕ} {r s : ℝ} (hr : 0 < r) :
    ∃ C ≥ 0, ∀ t ∈ Icc r s, fundamentalDistanceProfile n r - fundamentalDistanceProfile n t ≤ C*(t-r) := by
  let F := fundamentalDistanceProfile n
  have smooth (x : ℝ) (hx : x ∈ Icc r s) : ContDiffAt ℝ 2 F x := by
    have hp : 0 < x := hr.trans_le hx.1
    by_cases hn : n = 2
    · change ContDiffAt ℝ 2 (fun t : ℝ => if n = 2 then -2*Real.log t else t^(2-(n:ℝ))) x
      simp only [if_pos hn]
      exact contDiffAt_const.mul (Real.contDiffAt_log.mpr hp.ne')
    · change ContDiffAt ℝ 2 (fun t : ℝ => if n = 2 then -2*Real.log t else t^(2-(n:ℝ))) x
      simp only [if_neg hn]
      exact Real.contDiffAt_rpow_const_of_ne hp.ne'
  have hDc : ContinuousOn (deriv F) (Icc r s) := by
    intro x hx
    have H := ((smooth x hx).fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply
      (continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) x)
    simpa only [fderiv_deriv] using H.continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hDc
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro t ht
  have G := norm_image_sub_le_of_norm_deriv_le_segment' (C := max C (0:ℝ))
    (fun x (hx : x ∈ Icc r t) => ((smooth x ⟨hx.1,hx.2.trans ht.2⟩).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt)
    (fun x hx => (hC x ⟨hx.1,hx.2.le.trans ht.2⟩).trans (le_max_left _ _)) t ⟨ht.1,le_rfl⟩
  rw [Real.norm_eq_abs] at G
  change F r - F t ≤ max C 0 * (t-r)
  linarith only [G,neg_le_abs (F t-F r)]

set_option maxHeartbeats 2000000 in
theorem harmonic_boundary_linear_growth_of_tangent_ball
    {Ω : Set E} (oΩ : IsOpen Ω) {p n : E} (hp : p ∈ frontier Ω) (hn : ‖n‖ = 1)
    {r M ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (small : 2*r*M ≤ 1/2)
    (side : ∀ x ∈ closure Ω ∩ closedBall p ρ, -(M * dist x p ^ 2) ≤ ⟪x-p,n⟫_ℝ)
    (hd : 2 ≤ d+1) :
    ∃ C ≥ 0, ∀ {u : E → ℝ}, ContDiffOn ℝ ∞ u (Ω ∩ ball p (2*ρ)) →
      HarmonicOnNhd u (Ω ∩ ball p (2*ρ)) →
      (∀ z ∈ frontier Ω ∩ closedBall p ρ, Tendsto u (𝓝[Ω ∩ ball p (2*ρ)] z) (𝓝 0)) →
      ∀ {A : ℝ}, 0 ≤ A → (∀ x ∈ Ω ∩ ball p (2*ρ), u x ≤ A) →
      ∀ x ∈ Ω ∩ ball p ρ, u x ≤ C*A*dist x p := by
  let q := p-r • n
  let F := fundamentalDistanceProfile (d+1)
  let t := Real.sqrt (r^2+ρ^2/2)
  have rt : r < t := by
    apply (Real.lt_sqrt (by positivity)).2
    nlinarith only [hρ, sq_pos_of_pos hρ]
  let c := F r-F t
  have c0 : 0 < c := sub_pos.mpr (fundamentalDistanceProfile_strictAnti hd hr rt)
  obtain ⟨K,K0,Kb⟩ := fundamentalDistanceProfile_locally_lipschitz (n := d+1) (s := r+ρ) hr
  refine ⟨K/c,div_nonneg K0 c0.le,?_⟩
  intro u us uh uZ A A0 uA x hx
  let D := Ω ∩ ball p ρ
  let V := Ω ∩ ball p (2*ρ)
  let B (y : E) := (F r - sourceFundamentalPotential q y)/c
  let w (y : E) := u y - A*B y
  have bd {y : E} (hy : y ∈ closure D) : y ∈ closure Ω ∩ closedBall p ρ :=
    ⟨closure_mono inter_subset_left hy,closure_minimal (inter_subset_right.trans ball_subset_closedBall)
      isClosed_closedBall hy⟩
  have dt {y : E} (hy : y ∈ closure D) : r ≤ dist y q ∧ dist y q-r ≤ dist y p :=
    exterior_tangent_ball_distance_bounds hr hn (by linarith) (side y (bd hy))
  have eqB (y : E) : B y = (F r-F (dist y q))/c := by
    dsimp [B,F]
    rw [fundamentalPotential_eq_distanceProfile]
  have ma {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : F b ≤ F a := by
    rcases hab.eq_or_lt with he | hh
    · rw [he]
    · exact (fundamentalDistanceProfile_strictAnti hd ha hh).le
  have B0 {y : E} (hy : y ∈ closure D) : 0 ≤ B y := by
    rw [eqB]
    exact div_nonneg (sub_nonneg.mpr (ma hr (dt hy).1)) c0.le
  have B1 {y : E} (hy : y ∈ closure D) (hyρ : ρ ≤ dist y p) : 1 ≤ B y := by
    have h := exterior_tangent_ball_uniform_outer_gap hr hn small (side y (bd hy)) hρ.le hyρ
    rw [eqB,le_div_iff₀ c0,one_mul]
    exact sub_le_sub_left (ma (hr.trans rt) h) _
  have Bs {y : E} (hy : y ∈ closure D) : ContDiffAt ℝ ∞ B y :=
    (contDiffAt_const.sub (sourceFundamentalPotential_contDiffAt
      (dist_pos.mp (hr.trans_le (dt hy).1)))).div contDiffAt_const c0.ne'
  have Bh : HarmonicOnNhd B D := by
    have fH : HarmonicOnNhd (sourceFundamentalPotential q) D := fun y hy =>
      sourceFundamentalPotential_harmonicAt (dist_pos.mp (hr.trans_le (dt (subset_closure hy)).1))
    have cH : HarmonicOnNhd (fun _ : E ↦ F r) D :=
      fun y _ ↦ ⟨contDiffAt_const,Eventually.of_forall fun z ↦ by
        change Δ (fun _ : E ↦ F r) z = 0
        simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,iteratedFDeriv_const_of_ne]⟩
    have heq : B = c⁻¹ • ((fun _ : E ↦ F r)+(-1:ℝ) • sourceFundamentalPotential q) := by
      funext y
      change (F r-sourceFundamentalPotential q y)/c = c⁻¹*(F r + (-1)*sourceFundamentalPotential q y)
      rw [div_eq_inv_mul]
      ring
    exact heq.symm ▸ (cH.add (fH.const_smul (c := -1))).const_smul (c := c⁻¹)
  have oD : IsOpen D := oΩ.inter isOpen_ball
  have oV : IsOpen V := oΩ.inter isOpen_ball
  have DV : D ⊆ V := inter_subset_inter_right _ (ball_subset_ball (by linarith))
  have Dc : IsCompact (closure D) :=
    (isBounded_ball.subset (show D ⊆ ball p ρ from inter_subset_right)).isCompact_closure
  have Dproper : D ≠ univ := fun H => (oΩ.frontier_eq.le hp).2
    (show p ∈ D from H ▸ mem_univ _).1
  have ws : ContDiffOn ℝ ∞ w D :=
    (us.mono DV).sub (contDiffOn_const.mul (fun y hy => (Bs (subset_closure hy)).contDiffWithinAt))
  have wh : HarmonicOnNhd w D := by
    have eq : w = u+(-A) • B := by funext y; change u y-A*B y = u y+(-A)*B y; ring
    exact eq.symm ▸ ((uh.mono DV).add (Bh.const_smul (c := -A)))
  have wz (y : E) (hy : y ∈ frontier D) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ z in 𝓝[D] y, w z ≤ ε := by
    have yC := frontier_subset_closure hy
    have yy := bd yC
    by_cases yΩ : y ∈ Ω
    · have yρ : ρ ≤ dist y p := by
        by_contra! lt
        exact (oD.frontier_eq.le hy).2 ⟨yΩ,lt⟩
      have yV : y ∈ V := ⟨yΩ,show dist y p < 2*ρ by have hd : dist y p ≤ ρ := yy.2; linarith⟩
      have w0 : w y ≤ 0 := by
        have H := mul_le_mul_of_nonneg_left (B1 yC yρ) A0
        rw [mul_one] at H
        exact sub_nonpos.mpr ((uA y yV).trans H)
      have wc : ContinuousAt w y := ((us y yV).continuousWithinAt.continuousAt (oV.mem_nhds yV)).sub
        (continuousAt_const.mul (Bs yC).continuousAt)
      have ev : ∀ᶠ z in 𝓝 y, w z < ε := wc (Iio_mem_nhds (w0.trans_lt hε))
      exact (ev.filter_mono nhdsWithin_le_nhds).mono fun _ hz => hz.le
    · have hf : y ∈ frontier Ω ∩ closedBall p ρ := ⟨oΩ.frontier_eq.ge ⟨yy.1,yΩ⟩,yy.2⟩
      have ev0 : ∀ᶠ z in 𝓝[V] y, u z < ε := uZ y hf (Iio_mem_nhds hε)
      have ev : ∀ᶠ z in 𝓝[D] y, u z < ε := ev0.filter_mono (nhdsWithin_mono _ DV)
      filter_upwards [ev,self_mem_nhdsWithin] with z h1 h2
      exact (sub_le_self _ (mul_nonneg A0 (B0 (subset_closure h2)))).trans h1.le
  have h := sub_nonpos.mp (smooth_harmonic_nonpositive_of_boundary_limsup oD Dc Dproper ws wh wz x hx)
  have dtx := dt (subset_closure hx)
  have distup : dist x q ≤ r+ρ := by
    have hρ' : dist x p ≤ ρ := hx.2.le
    linarith [dtx.2]
  have bx : B x ≤ (K/c)*dist x p := by
    rw [eqB, div_mul_eq_mul_div]
    apply (div_le_div_iff_of_pos_right c0).2
    exact (Kb _ ⟨dtx.1,distup⟩).trans (mul_le_mul_of_nonneg_left dtx.2 K0)
  exact h.trans ((mul_le_mul_of_nonneg_left bx A0).trans_eq (by ring))

#print axioms fundamentalDistanceProfile_locally_lipschitz
#print axioms harmonic_boundary_linear_growth_of_tangent_ball
end
end WassersteinHarmonicMapUniqueness
