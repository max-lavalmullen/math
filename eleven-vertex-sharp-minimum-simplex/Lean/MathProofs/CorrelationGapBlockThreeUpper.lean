import MathProofs.CorrelationGapBlockThreeSharp
import MathProofs.CorrelationGapBlockMoments
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000

def centeredOcc {l:ℕ}(S:Bundle (Ground 3 l))(i:Fin 3):ℝ:=occupancy S i-1/3

theorem centeredOcc_mean {l:ℕ}(hl:0<l)(q:Law (Ground 3 l))
    (hq:IsPI q (fun _=>1/3))(i:Fin 3):
    expect q (fun S=>centeredOcc S i)=0:=by
  unfold centeredOcc
  rw [expect_fn_sub,occupancy_mean hl q _ hq,expect_fn_const q _ hq.toHasMarginals]
  ring

theorem centeredOcc_cov {l:ℕ}(hl:0<l)(q:Law (Ground 3 l))
    (hq:IsPI q (fun _=>1/3))(i j:Fin 3):
    expect q (fun S=>centeredOcc S i*centeredOcc S j)=
    if i=j then 2/(9*(l:ℝ)) else 0:=by
  unfold centeredOcc
  rw [occupancy_covariance hl q _ hq]
  split <;> ring

def thirdOcc {l:ℕ}(S:Bundle (Ground 3 l)):ℝ:=
  centeredOcc S 0*centeredOcc S 1*centeredOcc S 2

theorem coverage_centered_expansion {l:ℕ}(S:Bundle (Ground 3 l)):
    coverage S=19/27+(4/9)*(centeredOcc S 0+centeredOcc S 1+centeredOcc S 2)
      -(2/3)*(centeredOcc S 0*centeredOcc S 1+centeredOcc S 1*centeredOcc S 2+
        centeredOcc S 2*centeredOcc S 0)+thirdOcc S:=by
  unfold coverage thirdOcc centeredOcc
  rw [Fin.prod_univ_three]
  ring

theorem coverage_third_expect {l:ℕ}(hl:0<l)(q:Law (Ground 3 l))
    (hq:IsPI q (fun _=>1/3)):
    expect q coverage=19/27+expect q thirdOcc:=by
  rw [show coverage (m:=3) (l:=l)=(fun S=>19/27+(4/9)*(centeredOcc S 0+centeredOcc S 1+centeredOcc S 2)
      -(2/3)*(centeredOcc S 0*centeredOcc S 1+centeredOcc S 1*centeredOcc S 2+
        centeredOcc S 2*centeredOcc S 0)+thirdOcc S) by
      funext S;exact coverage_centered_expansion S]
  rw [expect_fn_add,expect_fn_sub,expect_fn_add,expect_fn_const q _ hq.toHasMarginals,
      expect_fn_scale,expect_fn_scale]
  simp_rw [expect_fn_add,centeredOcc_mean hl q hq,centeredOcc_cov hl q hq]
  norm_num [show (0:Fin 3)≠1 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide]

theorem three_block_sharp_upper {l:ℕ}(hl:0<l)(q:Law (Ground 3 l))
    (hq:IsPI q (fun _=>1/3)):
    expect q coverage≤19/27+49/(486*(l:ℝ)):=by
  let Q : Bundle (Ground 3 l)→ℝ:=fun S=>(49/324)*
    (centeredOcc S 0^2+centeredOcc S 1^2+centeredOcc S 2^2)+(23/324)*
    (centeredOcc S 0*centeredOcc S 1+centeredOcc S 1*centeredOcc S 2+
      centeredOcc S 2*centeredOcc S 0)
  have bound:∀S:Bundle (Ground 3 l),thirdOcc S≤Q S:=by
    intro S
    have H:∀i:Fin 3,-(1/3:ℝ)≤centeredOcc S i ∧ centeredOcc S i≤2/3:=by
      intro i
      have B:=occupancy_bounds hl S i
      unfold centeredOcc
      constructor <;> linarith
    have K:=MathProofs.CorrelationGapBlockThreeSharp.cubic_majorant
      (centeredOcc S 0) (centeredOcc S 1) (centeredOcc S 2)
      (H 0).1 (H 0).2 (H 1).1 (H 1).2 (H 2).1 (H 2).2
    unfold MathProofs.CorrelationGapBlockThreeSharp.P at K
    unfold thirdOcc Q
    linarith only [K]
  have E:expect q thirdOcc≤expect q Q:=by
    unfold expect
    exact sum_le_sum (fun S _=>mul_le_mul_of_nonneg_left (bound S) (hq.nonneg S))
  have V:expect q Q=49/(486*(l:ℝ)):=by
    unfold Q
    rw [expect_fn_add,expect_fn_scale,expect_fn_scale]
    simp_rw [expect_fn_add,pow_two,centeredOcc_cov hl q hq]
    norm_num [show (0:Fin 3)≠1 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide] <;> ring
  rw [coverage_third_expect hl q hq]
  linarith only [E,V]

#print axioms coverage_third_expect
#print axioms three_block_sharp_upper
end
end MathProofs.CorrelationGapBlock
