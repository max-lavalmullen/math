import MathProofs.CorrelationGapBlockThreeWitness
import MathProofs.CorrelationGapBlockOrbitRestriction
import MathProofs.CorrelationGapBlockThreeUpper
import Mathlib.Analysis.SpecificLimits.Basic
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def threeValues (l:ℕ):Set ℝ:={v | ∃q:Law (Ground 3 l),IsPI q (fun _=>1/3) ∧ v=expect q coverage}
def threeOpt (l:ℕ):ℝ:=sSup (threeValues l)

def largeSize (l:ℕ):ℕ:=21*(l/21+1)

theorem largeSize_bounds (l:ℕ):0<l/21+1 ∧ l≤largeSize l ∧ largeSize l≤l+21:=by
  unfold largeSize
  omega

theorem threeWitness_restricted (l:ℕ)(hl:0<l):
    ∃q:Law (Ground 3 l),IsPI q (fun _=>1/3) ∧
      expect q coverage=19/27+49/(486*(largeSize l:ℝ))-7/(162*(largeSize l:ℝ)^2):=by
  obtain ⟨N,H,_⟩:=largeSize_bounds l
  let n:=l/21+1
  let e:=restrictBlock 3 l (largeSize l) H
  let q:=threeWitness n
  have P:IsPI q (fun _=>1/3):=threeWitness_PI n N
  refine ⟨pullLaw e q,pullLaw_PI e q _ P,?_⟩
  have K:=mixture_restriction_coverage hl H (threeWeights (21*n:ℕ)) (threeSeed n)
  change expect (pullLaw e q) coverage=expect q coverage at K
  rw [K]
  exact threeWitness_coverage n N

theorem threeOpt_bounds (l:ℕ)(hl:0<l):
    19/27+49/(486*(largeSize l:ℝ))-7/(162*(largeSize l:ℝ)^2)≤threeOpt l ∧
      threeOpt l≤19/27+49/(486*(l:ℝ)):=by
  obtain ⟨q,P,E⟩:=threeWitness_restricted l hl
  have member:expect q coverage∈threeValues l:=⟨q,P,rfl⟩
  have bd:∀v∈threeValues l,v≤19/27+49/(486*(l:ℝ)):=by
    rintro v ⟨r,R,rfl⟩
    exact three_block_sharp_upper hl r R
  unfold threeOpt
  constructor
  · rw [←E]
    exact le_csSup ⟨_,bd⟩ member
  · exact csSup_le ⟨_,member⟩ bd

theorem threeOpt_multiples_bounds (n:ℕ)(hn:0<n):
    19/27+49/(486*((21*n:ℕ):ℝ))-7/(162*((21*n:ℕ):ℝ)^2)≤threeOpt (21*n) ∧
      threeOpt (21*n)≤19/27+49/(486*((21*n:ℕ):ℝ)):=by
  have H:0<21*n:=by omega
  have P:=threeWitness_PI n hn
  have E:=threeWitness_coverage n hn
  have M:expect (threeWitness n) coverage∈threeValues (21*n):=⟨_,P,rfl⟩
  have bd:∀v∈threeValues (21*n),v≤19/27+49/(486*((21*n:ℕ):ℝ)):=by
    rintro v ⟨r,R,rfl⟩
    exact three_block_sharp_upper H r R
  unfold threeOpt
  exact ⟨by rw [←E];exact le_csSup ⟨_,bd⟩ M,csSup_le ⟨_,M⟩ bd⟩

theorem threeOpt_scaled_bounds (l:ℕ)(hl:0<l):
    49/486-175/(81*(l:ℝ))≤(l:ℝ)*(threeOpt l-19/27) ∧
      (l:ℝ)*(threeOpt l-19/27)≤49/486:=by
  obtain ⟨_,H,H'⟩:=largeSize_bounds l
  have lp:0<(l:ℝ):=by exact_mod_cast hl
  have hp:(l:ℝ)≤(largeSize l:ℝ):=by exact_mod_cast H
  have hp':(largeSize l:ℝ)≤(l:ℝ)+21:=by exact_mod_cast H'
  let L:ℝ:=largeSize l
  have Lp:0<L:=lt_of_lt_of_le lp hp
  have L1:(l:ℝ)≤L:=hp
  have L2:L≤(l:ℝ)+21:=hp'
  obtain ⟨A,B⟩:=threeOpt_bounds l hl
  change 19/27+49/(486*L)-7/(162*L^2)≤threeOpt l at A
  have B1: (l:ℝ)*(threeOpt l-19/27)≤49/486:=by
    have X:=mul_le_mul_of_nonneg_left B lp.le
    have E:(l:ℝ)*(49/(486*(l:ℝ)))=49/486:=by field_simp [lp.ne'] <;> ring
    linarith only [X,E]
  have C1:(L-(l:ℝ))/L≤21/(l:ℝ):=by
    apply (div_le_div_iff₀ Lp lp).2
    have V:=mul_le_mul_of_nonneg_right (show L-(l:ℝ)≤21 by linarith) lp.le
    linarith only [V,mul_le_mul_of_nonneg_left L1 (show (0:ℝ)≤21 by norm_num)]
  have C2:(l:ℝ)/L^2≤1/(l:ℝ):=by
    apply (div_le_div_iff₀ (sq_pos_of_pos Lp) lp).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr L1) (show 0≤L+(l:ℝ) by positivity)]
  have C3:49/486-(l:ℝ)*(49/(486*L)-7/(162*L^2))=
    (49/486)*((L-(l:ℝ))/L)+(7/162)*((l:ℝ)/L^2):=by
    field_simp [Lp.ne'] <;> ring
  have C4:=mul_le_mul_of_nonneg_left C1 (show (0:ℝ)≤49/486 by norm_num)
  have C5:=mul_le_mul_of_nonneg_left C2 (show (0:ℝ)≤7/162 by norm_num)
  have C6:(49/486)*(21/(l:ℝ))+(7/162)*(1/(l:ℝ))=175/(81*(l:ℝ)):=by ring
  have C7:=mul_le_mul_of_nonneg_left A lp.le
  exact ⟨by linarith only [C3,C4,C5,C6,C7],B1⟩

theorem threeOpt_sharp_limit:
    Tendsto (fun l:ℕ=>(l:ℝ)*(threeOpt l-19/27)) atTop (𝓝 (49/486)):=by
  have I:Tendsto (fun l:ℕ=>(l:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have H:Tendsto (fun l:ℕ=>(49/486:ℝ)-175/(81*(l:ℝ))) atTop (𝓝 (49/486)):=by
    have C:Tendsto (fun _:ℕ=>(49/486:ℝ)) atTop (𝓝 (49/486)):=tendsto_const_nhds
    have V:=C.sub (I.const_mul (175/81:ℝ))
    convert V using 1
    · funext l;ring
    · ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with l hl
    exact (threeOpt_scaled_bounds l hl).1
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with l hl
    exact (threeOpt_scaled_bounds l hl).2

#print axioms threeWitness_restricted
#print axioms threeOpt_bounds
#print axioms threeOpt_multiples_bounds
#print axioms threeOpt_scaled_bounds
#print axioms threeOpt_sharp_limit
end
end MathProofs.CorrelationGapBlock
