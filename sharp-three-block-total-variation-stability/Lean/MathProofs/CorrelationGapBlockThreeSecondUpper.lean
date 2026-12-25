import MathProofs.CorrelationGapBlockThreeSecondActual
import MathProofs.CorrelationGapBlockThreePerturbGlobal
import MathProofs.CorrelationGapBlockThreeLimit
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockThreeSharp
open MathProofs.CorrelationGapBlockThreeLattice
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def residueCorrection (r:ℕ):ℝ:=residueIntercept r-7*residueSlope r/36

theorem residueCorrection_values:
  residueCorrection 0=343/11664 ∧ residueCorrection 1=893/11664 ∧ residueCorrection 2=89/972:=by
  norm_num [residueCorrection,residueIntercept,residueSlope]

theorem residue_slope_bound (r:ℕ):|residueSlope r|≤1:=by
  unfold residueSlope
  split
  · apply abs_le.mpr; constructor <;> norm_num
  · split <;> apply abs_le.mpr <;> constructor <;> norm_num

theorem residue_intercept_bound (r:ℕ):residueIntercept r≤1:=by
  unfold residueIntercept
  split <;> norm_num

theorem second_upper_eventual (r:ℕ):
    ∀ᶠ l:ℕ in atTop,l%3=r→∀q:Law (Ground 3 l),IsPI q (fun _=>1/3)→
      expect q coverage≤19/27+49/486*(1/(l:ℝ))-
        residueCorrection r*(1/(l:ℝ))^2+(50000000/3)*(1/(l:ℝ))^3:=by
  let s:=residueSlope r
  let k:=residueIntercept r
  obtain ⟨t0,T,H⟩:=perturbed_dual_global s k (residue_slope_bound r) (residue_intercept_bound r)
  have I:Tendsto (fun l:ℕ=>1/(l:ℝ)) atTop (𝓝 0):=by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),I.eventually (eventually_lt_nhds T)] with l hl lt
  intro lr q hq
  let t:ℝ:=1/(l:ℝ)
  have lp:0<(l:ℝ):=by exact_mod_cast hl
  have tp:0<t:=by positivity
  have point:∀S:Bundle (Ground 3 l),
      t*R s (centeredOcc S 0) (centeredOcc S 1) (centeredOcc S 2)+t^2*k-
        P (centeredOcc S 0) (centeredOcc S 1) (centeredOcc S 2)≤
      10000000*t^3+10000000*t^2*sqNorm (centeredOcc S 0) (centeredOcc S 1) (centeredOcc S 2):=by
    intro S
    have B:∀i:Fin 3,-(1/3:ℝ)≤centeredOcc S i ∧ centeredOcc S i≤2/3:=by
      intro i
      have A:=occupancy_bounds hl S i
      unfold centeredOcc
      constructor <;> linarith
    have G:=residue_grid hl S
    rw [lr] at G
    exact H t tp lt.le _ _ _ (B 0).1 (B 0).2 (B 1).1 (B 1).2 (B 2).1 (B 2).2 G
  have E:expect q (fun S=>t*R s (centeredOcc S 0) (centeredOcc S 1) (centeredOcc S 2)+t^2*k-
        P (centeredOcc S 0) (centeredOcc S 1) (centeredOcc S 2))≤
      expect q (fun S=>10000000*t^3+(10000000*t^2)*sqNorm (centeredOcc S 0) (centeredOcc S 1) (centeredOcc S 2)):=by
    unfold expect
    exact sum_le_sum (fun S _=>mul_le_mul_of_nonneg_left (point S) (hq.nonneg S))
  rw [expect_fn_sub,expect_fn_add,expect_fn_scale,expect_fn_const q _ hq.toHasMarginals,
    expect_P_centered hl q hq,expect_R_centered hl q hq,expect_fn_add,
    expect_fn_const q _ hq.toHasMarginals,expect_fn_scale,expect_sqNorm_centered hl q hq] at E
  have F:2/(3*(l:ℝ))=(2/3)*t:=by dsimp [t];ring
  have J:-(7*s)/(36*(l:ℝ))=-(7*s/36)*t:=by dsimp [t];ring
  have K:49/(486*(l:ℝ))=(49/486)*t:=by dsimp [t];ring
  rw [F,J,K] at E
  change expect q coverage≤19/27+49/486*t-(k-7*s/36)*t^2+(50000000/3)*t^3
  nlinarith only [E]

#print axioms second_upper_eventual
end
end MathProofs.CorrelationGapBlock
