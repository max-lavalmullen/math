import MathProofs.CorrelationGapBlockMinimumRatCertificate
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0

def momentQ (L:ℕ):Fin 4 → ℚ:=![1,L,((L:ℚ)^2+2*L)/3,(L:ℚ)^2/3]
def signQ {n:ℕ}(s:Fin n → Bool)(i:Fin n):ℚ:=if s i then 1 else -1

theorem momentQ_cast (L:ℕ)(i:Fin 4):(momentQ L i:ℝ)=momentVector L i:=by
  fin_cases i <;> simp [momentQ,momentVector] <;> push_cast <;> ring

theorem signQ_cast {n:ℕ}(s:Fin n → Bool)(i:Fin n):(signQ s i:ℝ)=signReal (s i):=by
  cases E:s i <;> simp [signQ,signReal,E]

theorem unique_finite_tv_upper {L n:ℕ}(hL:0 < L)
    (c:Fin n → SortedGrid L)(inj:Function.Injective c)(roots:Fin n → Triple)(rootEq:∀i,toTriple (c i)=roots i)
    (wQ:Fin n → ℚ)(minP H:ℚ)
    (minval:sharpMinValue L=2/3+(minP:ℝ)/(L:ℝ)^3)
    (certs:∀s:Fin n → Bool,∃k:ℚ,∃a:Fin 4 → ℚ,
      rationalCert L roots (signQ s) k a∧k≤ H∧
      (∑i,a i*momentQ L i)≤ (∑i,wQ i*signQ s i)-k*minP)
    (q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))≤
      ((H:ℝ)*(L:ℝ)^3/2)*(expect q coverage-sharpMinValue L):=by
  obtain ⟨s,S⟩:=(signReward_tv c inj (gridProb q) (gridProb_nonneg q hq) (fun i=>(wQ i:ℝ))).2
  obtain ⟨k,a,cert,kH,mom⟩:=certs s
  have E:=affine_moment_bound (gridProb q) (gridProb_nonneg q hq) (gridProb_has_moments hL q hq)
    (rewardR c (fun i=>(signQ s i:ℝ))) (k:ℝ) (fun i=>(a i:ℝ))
    (rationalCert_bound c inj roots rootEq (signQ s) k a cert)
  simp_rw [signQ_cast,rewardR_sign] at E
  have M:((∑i,a i*momentQ L i:ℚ):ℝ)≤((∑i,wQ i*signQ s i:ℚ):ℝ)-(k:ℝ)*(minP:ℝ):=by exact_mod_cast mom
  push_cast at M
  simp_rw [momentQ_cast,signQ_cast] at M
  have G:=gridProd_gap hL q hq
  have LP:0 < (L:ℝ)^3:=pow_pos (by exact_mod_cast hL) _
  have P:(∑x,gridProb q x*gridProd x)-(minP:ℝ)=(expect q coverage-sharpMinValue L)*(L:ℝ)^3:=by
    rw [G,minval]
    field_simp [LP.ne'] <;> ring
  have N:0≤ expect q coverage-sharpMinValue L:=sub_nonneg.mpr ((all_sizes_minimum L hL).1 q hq)
  have V:0≤(∑x,gridProb q x*gridProd x)-(minP:ℝ):=by rw [P];exact mul_nonneg N LP.le
  have K:(k:ℝ)≤ (H:ℝ):=by exact_mod_cast kH
  have U:=mul_le_mul_of_nonneg_right K V
  have W:2*tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))≤(H:ℝ)*((∑x,gridProb q x*gridProd x)-(minP:ℝ)):=by
    linarith only [S,E,M,U]
  rw [P] at W
  linarith only [W]

#print axioms unique_finite_tv_upper
end
end MathProofs.CorrelationGapBlockGridReduction
