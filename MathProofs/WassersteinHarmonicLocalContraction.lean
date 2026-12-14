import MathProofs.WassersteinHarmonicAnnularBarrier
import MathProofs.WassersteinBoundaryLimsupMaximum

/-! Barrier contraction for an arbitrary local smooth harmonic function
whose boundary limsup is zero on the relevant patch. The resulting
growth-step dichotomy can be combined with power depth control. -/
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

set_option maxHeartbeats 1300000 in
theorem bounded_rigid_harmonic_local_contraction {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω) (hn : 2 ≤ d+1) :
    ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ r₀ > 0, ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      ∀ {u : E → ℝ}, ContDiffOn ℝ ∞ u (Ω ∩ ball y r) → HarmonicOnNhd u (Ω ∩ ball y r) →
        (∀ z ∈ frontier Ω, dist z y ≤ r/2 →
          ∀ ε > (0:ℝ), ∀ᶠ x in 𝓝[Ω ∩ ball y r] z, u x ≤ ε) →
        ∀ {A : ℝ}, 0 ≤ A → (∀ x ∈ Ω ∩ ball y r, u x ≤ A) →
        ∀ x ∈ Ω, dist x y ≤ r/8 → u x ≤ ρ*A := by
  obtain ⟨ρ,hρ,r₀,r₀0,bar⟩ := bounded_rigid_uniform_harmonic_annular_barrier oΩ bΩ ch hn
  refine ⟨ρ,hρ,r₀,r₀0,?_⟩
  intro y hy r hr u us uh ub A A0 hum x hx hxy
  obtain ⟨B,Bs,Bh,Bc,B0,B1,Bρ⟩ := bar y hy r hr
  let D := Ω ∩ ball y (r/2)
  let V := Ω ∩ ball y r
  let w (z : E) := u z-A*B z
  have dV : D ⊆ V := inter_subset_inter_right _ (ball_subset_ball (by linarith [hr.1]))
  have dΩ : D ⊆ Ω := inter_subset_left
  have oD : IsOpen D := oΩ.inter isOpen_ball
  have oV : IsOpen V := oΩ.inter isOpen_ball
  have ws : ContDiffOn ℝ ∞ w D := (us.mono dV).sub (contDiffOn_const.mul (Bs.mono dΩ))
  have wh : HarmonicOnNhd w D := by
    have J := (uh.mono dV).add ((Bh.mono dΩ).const_smul (c:=-A))
    have eq : w = u+(-A) • B := by funext z; change u z-A*B z = u z+(-A)*B z; ring
    exact eq.symm ▸ J
  have K : IsCompact (closure D) := (bΩ.subset dΩ).isCompact_closure
  have Dp : D ≠ univ := fun H ↦ by
    have m : y ∈ Ω := (show y ∈ D from H ▸ mem_univ _).1
    exact (oΩ.frontier_eq.le hy).2 m
  have bd (z : E) (hz : z ∈ frontier D) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t in 𝓝[D] z, w t ≤ ε := by
    have zc : z ∈ closure D := frontier_subset_closure hz
    have zΩ : z ∈ closure Ω := closure_mono dΩ zc
    have zr : dist z y ≤ r/2 := (closure_minimal (inter_subset_right.trans ball_subset_closedBall)
      isClosed_closedBall zc)
    by_cases h : z ∈ Ω
    · have ze : r/2 ≤ dist z y := by
        by_contra! lt
        exact (oD.frontier_eq.le hz).2 ⟨h,lt⟩
      have zv : z ∈ V := ⟨h,show dist z y < r by linarith [hr.1]⟩
      have W0 : w z ≤ 0 := by
        have HH := mul_le_mul_of_nonneg_left (B1 z zΩ ze) A0
        rw [mul_one] at HH
        exact sub_nonpos.mpr ((hum z zv).trans HH)
      have Wc : ContinuousAt w z :=
        ((us z zv).continuousWithinAt.continuousAt (oV.mem_nhds zv)).sub
          (continuousAt_const.mul ((Bs z h).continuousWithinAt.continuousAt (oΩ.mem_nhds h)))
      have N : ∀ᶠ t in 𝓝 z, w t < ε := Wc (Iio_mem_nhds (W0.trans_lt hε))
      exact (N.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ ht.le
    · have zb : z ∈ frontier Ω := oΩ.frontier_eq.ge ⟨zΩ,h⟩
      filter_upwards [self_mem_nhdsWithin,(ub z zb zr ε hε).filter_mono (nhdsWithin_mono _ dV)] with t ht uε
      exact (sub_le_self _ (mul_nonneg A0 (B0 t (subset_closure ht.1)))).trans uε
  have H := smooth_harmonic_nonpositive_of_boundary_limsup oD K Dp ws wh bd
    x ⟨hx,show dist x y < r/2 by linarith [hr.1]⟩
  exact (sub_nonpos.mp H).trans (by rw [mul_comm ρ A]; exact mul_le_mul_of_nonneg_left (Bρ x (subset_closure hx) hxy) A0)

theorem bounded_rigid_harmonic_local_growth_step {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω) (hn : 2 ≤ d+1) :
    ∃ γ > (1:ℝ), ∃ r₀ > 0, ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      ∀ {u : E → ℝ}, ContDiffOn ℝ ∞ u (Ω ∩ ball y r) → HarmonicOnNhd u (Ω ∩ ball y r) →
        (∀ z ∈ frontier Ω, dist z y ≤ r/2 →
          ∀ ε > (0:ℝ), ∀ᶠ x in 𝓝[Ω ∩ ball y r] z, u x ≤ ε) →
        ∀ x ∈ Ω, dist x y ≤ r/8 → 0 < u x →
        ∃ z ∈ Ω ∩ ball y r, dist z x ≤ (9/8)*r ∧ γ*u x ≤ u z := by
  obtain ⟨ρ,hρ,r₀,r₀0,C⟩ := bounded_rigid_harmonic_local_contraction oΩ bΩ ch hn
  let γ := (1+ρ⁻¹)/2
  have γ1 : 1 < γ := by
    have J := (one_lt_inv₀ hρ.1).mpr hρ.2
    dsimp [γ]
    linarith
  have θ1 : ρ*γ < 1 := by
    have eq : ρ*γ = (ρ+1)/2 := by dsimp [γ]; field_simp [hρ.1.ne']; ring
    rw [eq]
    linarith [hρ.2]
  refine ⟨γ,γ1,r₀,r₀0,?_⟩
  intro y hy r hr u us uh ub x hx hxy xp
  by_contra! h
  have grow (z : E) (hz : z ∈ Ω ∩ ball y r) : u z ≤ γ*u x := by
    have d : dist z x ≤ (9/8)*r := by
      have j : dist z y < r := hz.2
      linarith [dist_triangle z y x,dist_comm y x]
    exact (h z hz d).le
  have up := C y hy r hr us uh ub (mul_nonneg (zero_lt_one.trans γ1).le xp.le) grow x hx hxy
  have lt : ρ*(γ*u x) < u x := by
    rw [← mul_assoc]
    simpa only [one_mul] using mul_lt_mul_of_pos_right θ1 xp
  exact (not_lt_of_ge up) lt

#print axioms bounded_rigid_harmonic_local_contraction
#print axioms bounded_rigid_harmonic_local_growth_step
end
end WassersteinHarmonicMapUniqueness
