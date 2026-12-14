import MathProofs.WassersteinExteriorAnnularBarrier
import MathProofs.WassersteinAmbientLocalizedBarrier

/-! Smooth weak Dirichlet lifts contract toward their boundary-data
bound at a fixed fraction of each scale. The outer cutoff is used only
where the lift is already below the barrier. -/
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 2000000 in
theorem ambient_harmonic_boundary_annular_step {Ω : Set E} (oΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    {f : E → ℝ} (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f)
    {c : zeroDirichletGraph Ω} (cc : AmbientHarmonicCorrection (smoothAmbientGraph fs fc) c)
    {v : E → ℝ} (vh : HarmonicOnNhd v Ω)
    (ve : v =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift (smoothAmbientGraph fs fc) c).val.1))
    {B : E → ℝ} (Bs : ContDiff ℝ ∞ B)
    (BΔ : ∀ x ∈ Ω, Δ B x ≤ 0)
    (B0 : ∀ x ∈ closure Ω, 0 ≤ B x)
    {y : E} {r ρ b A M : ℝ} (r0 : 0 < r) (A0 : 0 ≤ A) (M0 : 0 ≤ M)
    (B1 : ∀ x ∈ closure Ω, r/2 ≤ dist x y → 1 ≤ B x)
    (Bρ : ∀ x ∈ closure Ω, dist x y ≤ r/8 → B x ≤ ρ)
    (ft : ∀ x ∈ frontier Ω, f x ≤ b+M)
    (vt : ∀ x ∈ Ω, v x ≤ b+M)
    (fl : ∀ x ∈ frontier Ω, dist x y ≤ r → f x ≤ b)
    (vl : ∀ x ∈ Ω, dist x y ≤ r → v x ≤ b+A) :
    ∀ x ∈ Ω, dist x y ≤ r/8 → v x ≤ b+ρ*A := by
  let φ : ContDiffBump y := ⟨r/2,r,half_pos r0,half_lt_self r0⟩
  have φ0 (x : E) : 0 ≤ (1:ℝ)-φ x := sub_nonneg.mpr φ.le_one
  intro x hx dx
  by_contra! q
  let δ := (v x-(b+ρ*A))/2
  have δ0 : 0 < δ := by dsimp [δ]; linarith
  let C := (M+1)
  let F (z : E) := b+δ + A*B z + C*(1-φ z)
  have Cs : 0 ≤ C := by dsimp [C]; linarith
  have Fs : ContDiff ℝ ∞ F :=
    (contDiff_const.add (contDiff_const.mul Bs)).add (contDiff_const.mul (contDiff_const.sub φ.contDiff))
  have Fbd (z : E) (hz : z ∈ frontier Ω) : f z < F z := by
    have zp := mul_nonneg A0 (B0 z (frontier_subset_closure hz))
    by_cases dz : dist z y ≤ r
    · have zp' := mul_nonneg Cs (φ0 z)
      dsimp [F]
      linarith [fl z hz dz]
    · have zz : φ z = 0 := φ.zero_of_le_dist (le_of_not_ge dz)
      dsimp [F,C]
      rw [zz]
      linarith [ft z hz]
  have FΔ (z : E) (hz : z ∈ Ω) (qz : F z < v z) : Δ F z ≤ 0 := by
    have hzcl := subset_closure hz
    have zz : dist z y < r/2 := by
      by_contra! dz
      have bound := mul_le_mul_of_nonneg_left (B1 z hzcl dz) A0
      have zp := mul_nonneg A0 (B0 z hzcl)
      by_cases dr : dist z y ≤ r
      · have zp' := mul_nonneg Cs (φ0 z)
        dsimp [F] at qz
        linarith [vl z hz dr]
      · have δφ : φ z = 0 := φ.zero_of_le_dist (le_of_not_ge dr)
        dsimp [F,C] at qz
        rw [δφ] at qz
        linarith [vt z hz]
    have eq : F =ᶠ[𝓝 z] (fun w ↦ b+δ + A*B w) := by
      filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball y (r/2) from zz)] with w hw
      have e := φ.one_of_mem_closedBall (ball_subset_closedBall hw)
      simp [F,e]
    rw [(laplacian_congr_nhds eq).eq_of_nhds]
    have ceq : (fun w : E ↦ b+δ + A*B w) = (fun _ ↦ b+δ) + A • B := rfl
    have hB : ContDiffAt ℝ 2 B z := (contDiff_infty.mp Bs 2).contDiffAt
    have hAB : ContDiffAt ℝ 2 (A • B) z := hB.const_smul A
    rw [ceq,(contDiffAt_const : ContDiffAt ℝ 2 (fun _ : E ↦ b+δ) z).laplacian_add hAB,
      laplacian_smul A hB]
    have lz : Δ (fun _ : E ↦ b+δ) z = 0 := by
      rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
      simp [iteratedFDeriv_const_of_ne (by decide : (2:ℕ) ≠ 0)]
    rw [lz,zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos A0 (BΔ z hz)
  have top := ambient_harmonic_localized_barrier_upper oΩ hR sub (by omega)
    fs fc Fs Fbd cc vh ve FΔ x hx
  have e : φ x = 1 := φ.one_of_mem_closedBall (show dist x y ≤ r/2 by linarith)
  dsimp [F] at top
  rw [e,sub_self,mul_zero,add_zero] at top
  have bb := mul_le_mul_of_nonneg_left (Bρ x (subset_closure hx) dx) A0
  dsimp [δ] at top
  linarith

#print axioms ambient_harmonic_boundary_annular_step
end
end WassersteinHarmonicMapUniqueness
