import MathProofs.WassersteinExteriorCorkscrew
import MathProofs.WassersteinAnnularLaplacian
import MathProofs.WassersteinBoundaryMaximum

/-! Quantitative superharmonic barriers at all boundary points and all
small scales of the actual bounded Lipschitz source. -/
open Set Filter Metric InnerProductSpace
open scoped InnerProductSpace ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem inversePowerBarrier_contDiffAt {m : ℕ} {θ r : ℝ}
    (hr : 0 < r) {z x : E} (hx : x ≠ z) :
    ContDiffAt ℝ ∞ (inversePowerBarrier m θ r z) x := by
  let s (y : E) := ‖y-z‖^2 / r^2
  have q : ContDiff ℝ ∞ (fun y : E ↦ y-z) := contDiff_id.sub contDiff_const
  have sm : ContDiff ℝ ∞ s := ((contDiff_norm_sq ℝ).comp q).div_const _
  have s0 : s x ≠ 0 := div_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)))
    (pow_ne_zero _ hr.ne')
  have e : inversePowerBarrier m θ r z =
      (fun y ↦ (1 - (θ^2/s y)^m) / (1 - (θ^2/((3/8:ℝ)^2))^m)) := by
    funext y
    simp only [inversePowerBarrier,annularProfile,dist_eq_norm,div_pow,s]
  rw [e]
  exact (contDiffAt_const.sub ((contDiffAt_const.mul (sm.contDiffAt.inv s0)).pow m)).div_const _

theorem bounded_rigid_uniform_annular_barrier_raw {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (charts : HasRigidLipschitzBoundaryCharts Ω) :
    ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ r₀ > 0,
      ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀, ∃ B : E → ℝ,
        (∀ x ∈ closure Ω, ContDiffAt ℝ ∞ B x ∧ Δ B x ≤ 0 ∧ 0 ≤ B x) ∧
        (∀ x : E, r/2 ≤ dist x y → 1 ≤ B x) ∧
        (∀ x ∈ closure Ω, dist x y ≤ r/8 → B x ≤ ρ) := by
  obtain ⟨a,a0,r₀,r₀0,geo⟩ := bounded_rigid_uniform_exterior_corkscrew oΩ bΩ charts
  let θ : ℝ := min a (1/16)
  have θ0 : 0 < θ := lt_min a0 (by norm_num)
  have θmax : θ ≤ 1/16 := min_le_right ..
  have θa : θ ≤ a := min_le_left ..
  let m : ℕ := d+1
  have hm : m ≠ 0 := by dsimp [m]; omega
  obtain ⟨ρ,hρ,Bbounds⟩ := @inversePowerBarrier_annular_bounds E _ m hm θ θ0 θmax
  refine ⟨ρ,hρ,r₀,r₀0,?_⟩
  intro y hy r hr
  obtain ⟨z,zy,ballOut⟩ := exteriorCorkscrewAt_antitone (geo y hy) θa le_rfl r hr
  let B := inversePowerBarrier m θ r z
  obtain ⟨nonneg,outer,inner⟩ := Bbounds hr.1 zy
  have away (x : E) (hx : x ∈ closure Ω) : θ*r < dist x z := by
    by_contra! close
    exact (ballOut (show x ∈ closedBall z (θ*r) from close)).1 hx
  refine ⟨B,?_,outer,fun x hx hxy ↦ inner x (away x hx).le hxy⟩
  intro x hx
  have xz : x ≠ z := dist_pos.mp ((mul_pos θ0 hr.1).trans (away x hx))
  exact ⟨inversePowerBarrier_contDiffAt hr.1 xz,
    inversePowerBarrier_laplacian_nonpos (show d+1 ≤ m from le_rfl) θ0 θmax hr.1 xz,
    nonneg x (away x hx).le⟩

theorem bounded_rigid_uniform_annular_barrier {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (charts : HasRigidLipschitzBoundaryCharts Ω) :
    ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ r₀ > 0,
      ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀, ∃ B : E → ℝ,
        ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧
        (∀ x ∈ Ω, Δ B x ≤ 0) ∧ (∀ x ∈ closure Ω, 0 ≤ B x) ∧
        (∀ x ∈ closure Ω, r/2 ≤ dist x y → 1 ≤ B x) ∧
        (∀ x ∈ closure Ω, dist x y ≤ r/8 → B x ≤ ρ) := by
  obtain ⟨a,a0,r₀,r₀0,geo⟩ := bounded_rigid_uniform_exterior_corkscrew oΩ bΩ charts
  let θ : ℝ := min a (1/16)
  have θ0 : 0 < θ := lt_min a0 (by norm_num)
  have θmax : θ ≤ 1/16 := min_le_right ..
  have θa : θ ≤ a := min_le_left ..
  let m : ℕ := d+1
  have hm : m ≠ 0 := by dsimp [m]; omega
  obtain ⟨ρ,hρ,Bbounds⟩ := @inversePowerBarrier_annular_bounds E _ m hm θ θ0 θmax
  refine ⟨ρ,hρ,r₀,r₀0,?_⟩
  intro y hy r hr
  obtain ⟨z,zy,ballOut⟩ := exteriorCorkscrewAt_antitone (geo y hy) θa le_rfl r hr
  let B := inversePowerBarrier m θ r z
  obtain ⟨nonneg,outer,inner⟩ := Bbounds hr.1 zy
  have away (x : E) (hx : x ∈ closure Ω) : θ*r < dist x z := by
    by_contra! close
    exact (ballOut (show x ∈ closedBall z (θ*r) from close)).1 hx
  obtain ⟨R,Rcl⟩ := (Metric.isBounded_iff_subset_closedBall (0:E)).mp bΩ.closure
  let U := ball (0:E) (R+1) ∩ {x : E | θ*r/2 < dist x z}
  have Uo : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (continuous_id.dist continuous_const))
  have Ub : Bornology.IsBounded U := isBounded_ball.subset inter_subset_left
  have hU : closure Ω ⊆ U := by
    intro x hx
    refine ⟨closedBall_subset_ball (by linarith) (Rcl hx),?_⟩
    change θ*r/2 < dist x z
    linarith [away x hx,mul_pos θ0 hr.1]
  obtain ⟨χ,χs,χc,_,χ1,χU⟩ :=
    smooth_cutoff_for_closed_subset_bounded_open Uo Ub isClosed_closure hU
  let F (x : E) := χ x * B x
  have Fval (x : E) (hx : x ∈ closure Ω) : F x = B x := by simp [F,χ1 x hx]
  have Fs : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = z
    · subst x
      have e : F =ᶠ[𝓝 z] (fun _ ↦ 0) := by
        filter_upwards [ball_mem_nhds z (half_pos (mul_pos θ0 hr.1))] with x hx
        have hx' : dist x z < θ*r/2 := hx
        have hn : x ∉ U := fun j ↦ (not_lt_of_ge hx'.le) j.2
        have hχ : χ x = 0 := by
          by_contra nz
          exact hn (χU ▸ (show x ∈ Function.support χ from nz))
        simp [F,hχ]
      exact contDiffAt_const.congr_of_eventuallyEq e
    · exact χs.contDiffAt.mul (inversePowerBarrier_contDiffAt hr.1 hx)
  refine ⟨F,Fs,χc.mul_right,?_,?_,?_,?_⟩
  · intro x hx
    have e : F =ᶠ[𝓝 x] B := (show ∀ᶠ y in 𝓝 x, y ∈ Ω from oΩ.mem_nhds hx).mono (fun y hy ↦ Fval y (subset_closure hy))
    have xz : x ≠ z := dist_pos.mp ((mul_pos θ0 hr.1).trans (away x (subset_closure hx)))
    rw [(laplacian_congr_nhds e).eq_of_nhds]
    exact inversePowerBarrier_laplacian_nonpos (show d+1 ≤ m from le_rfl) θ0 θmax hr.1 xz
  · intro x hx
    rw [Fval x hx]
    exact nonneg x (away x hx).le
  · intro x hx hxy
    rw [Fval x hx]
    exact outer x hxy
  · intro x hx hxy
    rw [Fval x hx]
    exact inner x (away x hx).le hxy

#print axioms bounded_rigid_uniform_annular_barrier_raw
#print axioms bounded_rigid_uniform_annular_barrier
end
end WassersteinHarmonicMapUniqueness
