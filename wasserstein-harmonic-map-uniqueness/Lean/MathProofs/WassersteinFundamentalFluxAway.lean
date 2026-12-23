import MathProofs.WassersteinFundamentalPotential
import MathProofs.WassersteinLocalizedBarrierComparison
import MathProofs.WassersteinBoundaryMaximum

/-! The distributional flux vanishes on compact smooth tests supported
off the pole. Together with the radial cutoff calculation and local
mass bounds, this reduces the remaining normalization to an estimate
on shrinking supports. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure InnerProductSpace
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 1600000 in
theorem sourceFundamentalPotential_off_pole_flux_zero (p : E) {ψ : E → ℝ}
    (sm : ContDiff ℝ ∞ ψ) (cp : HasCompactSupport ψ) (away : p ∉ tsupport ψ) :
    (∫ x : E, inner ℝ (gradient (sourceFundamentalPotential p) x) (gradient ψ x) ∂ℒ) = 0 := by
  obtain ⟨R,Rsub⟩ := (Metric.isBounded_iff_subset_closedBall (0:E)).mp cp.isBounded
  obtain ⟨δ,δ0,δsub⟩ := Metric.isOpen_iff.mp (isClosed_tsupport ψ).isOpen_compl p away
  let K := closedBall (0:E) (R+1) ∩ {x : E | δ/2 ≤ dist x p}
  let U := ball (0:E) (R+2) ∩ {x : E | δ/4 < dist x p}
  have Ko : IsClosed K := isClosed_closedBall.inter
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have Uo : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (continuous_id.dist continuous_const))
  have KU : K ⊆ U := by
    intro x hx
    refine ⟨closedBall_subset_ball (by linarith) hx.1,?_⟩
    have hp : δ/2 ≤ dist x p := hx.2
    change δ/4 < dist x p
    linarith
  obtain ⟨χ,χs,χc,_,χ1,χU⟩ := smooth_cutoff_for_closed_subset_bounded_open Uo
    (isBounded_ball.subset inter_subset_left) Ko KU
  let v (x : E) := χ x * sourceFundamentalPotential p x
  have vs : ContDiff ℝ ∞ v := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases h : x = p
    · subst x
      have e : v =ᶠ[𝓝 p] (fun _ ↦ 0) := by
        filter_upwards [ball_mem_nhds p (show 0 < δ/4 by positivity)] with x hx
        have hn : x ∉ U := fun j ↦ (not_lt_of_ge (show dist x p ≤ δ/4 from hx.le)) j.2
        have x0 : χ x = 0 := by
          by_contra ne
          exact hn (χU ▸ (show x ∈ Function.support χ from ne))
        simp [v,x0]
      exact contDiffAt_const.congr_of_eventuallyEq e
    · exact χs.contDiffAt.mul (sourceFundamentalPotential_contDiffAt h)
  have vc : HasCompactSupport v := χc.mul_right
  have ve (x : E) (hx : x ∈ tsupport ψ) : v =ᶠ[𝓝 x] sourceFundamentalPotential p := by
    have xdp : δ ≤ dist x p := by
      by_contra! lt
      exact (δsub (show x ∈ ball p δ from lt)) hx
    have xdn : dist x (0:E) ≤ R := Rsub hx
    filter_upwards [ball_mem_nhds x (show 0 < min 1 (δ/2) by positivity)] with y hy
    have dy : dist y x < min 1 (δ/2) := hy
    have dy1 := dy.trans_le (min_le_left 1 (δ/2))
    have dyd := dy.trans_le (min_le_right 1 (δ/2))
    have yK : y ∈ K := by
      refine ⟨?_,?_⟩
      · change dist y 0 ≤ R+1
        linarith [dist_triangle y x 0]
      · change δ/2 ≤ dist y p
        linarith [dist_triangle x y p,dist_comm x y]
    simp [v,χ1 y yK]
  let b := smoothAmbientGraph sm cp
  have bv : (⇑b.val.1) =ᵐ[ℒ] ψ := (smooth_test_l2 sm cp).coeFn_toLp
  have bg : (⇑b.val.2) =ᵐ[ℒ] gradient ψ := (smooth_gradient_l2 sm cp).coeFn_toLp
  have eGrad : (∫ x, inner ℝ (gradient (sourceFundamentalPotential p) x) (gradient ψ x) ∂ℒ) =
      ∫ x, inner ℝ (gradient v x) (b.val.2 x) ∂ℒ := by
    apply integral_congr_ae
    filter_upwards [bg] with x hb
    change inner ℝ (gradient (sourceFundamentalPotential p) x) (gradient ψ x) =
      inner ℝ (gradient v x) (b.val.2 x)
    rw [hb]
    by_cases hx : x ∈ tsupport ψ
    · have h := (ve x hx).fderiv_eq (𝕜:=ℝ)
      unfold gradient
      rw [h]
    · have z : gradient ψ x = 0 := by simp [gradient,fderiv_of_notMem_tsupport ℝ hx]
      simp [z]
  rw [eGrad,graph_laplace_pairing b vs vc]
  have z : ∀ᵐ x ∂ℒ, b.val.1 x * Δ v x = 0 := by
    filter_upwards [bv] with x hx
    rw [hx]
    by_cases h : x ∈ tsupport ψ
    · have hn : x ≠ p := fun e ↦ away (e ▸ h)
      have lv := (laplacian_congr_nhds (ve x h)).eq_of_nhds.trans (sourceFundamentalPotential_laplacian_zero hn)
      simp [lv]
    · have e : ψ x = 0 := image_eq_zero_of_notMem_tsupport h
      simp [e]
  rw [integral_congr_ae z]
  simp

#print axioms sourceFundamentalPotential_off_pole_flux_zero
end
end WassersteinHarmonicMapUniqueness
