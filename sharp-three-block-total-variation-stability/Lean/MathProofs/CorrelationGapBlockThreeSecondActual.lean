import MathProofs.CorrelationGapBlockThreePerturbLocal
import MathProofs.CorrelationGapBlockThreeUpper
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockThreeSharp
open MathProofs.CorrelationGapBlockThreeLattice
noncomputable section
set_option maxHeartbeats 1500000

def blockCount {l:ℕ}(S:Bundle (Ground 3 l))(i:Fin 3):ℕ:=
  ((univ:Finset (Fin l)).filter (fun j=>S (i,j)=true)).card

theorem occupancy_blockCount {l:ℕ}(S:Bundle (Ground 3 l))(i:Fin 3):
    occupancy S i=(blockCount S i:ℝ)/(l:ℝ):=by
  unfold occupancy blockCount
  congr 1
  simp [bit,Finset.sum_boole]

def latticeIndex {l:ℕ}(S:Bundle (Ground 3 l))(i:Fin 3):ℤ:=
  (blockCount S i:ℤ)-(l/3:ℕ)

theorem centeredOcc_lattice {l:ℕ}(hl:0<l)(S:Bundle (Ground 3 l))(i:Fin 3):
    centeredOcc S i=(1/(l:ℝ))*((latticeIndex S i:ℝ)-(l%3:ℕ)/3):=by
  have lp:(l:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hl)
  have D:(l:ℝ)=3*((l/3:ℕ):ℝ)+(l%3:ℕ):=by exact_mod_cast (show l=3*(l/3)+l%3 by omega)
  have E:(latticeIndex S i:ℝ)=(blockCount S i:ℝ)-((l/3:ℕ):ℝ):=by
    unfold latticeIndex
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  unfold centeredOcc
  rw [occupancy_blockCount,E]
  field_simp [lp]
  linarith only [D]

def residueSlope (r:ℕ):ℝ:=if r=0 then -(49/324) else if r=1 then 1/324 else -(2/27)
def residueIntercept (r:ℕ):ℝ:=if r=0 then 0 else 25/324

theorem residue_grid {l:ℕ}(hl:0<l)(S:Bundle (Ground 3 l)):
    residueIntercept (l%3)*(1/(l:ℝ))^2+(1/(l:ℝ))*residueSlope (l%3)*
      (centeredOcc S 0+centeredOcc S 1+centeredOcc S 2)≤
      Q (centeredOcc S 0) (centeredOcc S 1) (centeredOcc S 2):=by
  let t:ℝ:=1/(l:ℝ)
  let a:=latticeIndex S 0
  let b:=latticeIndex S 1
  let c:=latticeIndex S 2
  have r:l%3=0∨l%3=1∨l%3=2:=by omega
  rw [centeredOcc_lattice hl S 0,centeredOcc_lattice hl S 1,centeredOcc_lattice hl S 2]
  change residueIntercept (l%3)*t^2+t*residueSlope (l%3)*
    (t*((a:ℝ)-(l%3:ℕ)/3)+t*((b:ℝ)-(l%3:ℕ)/3)+t*((c:ℝ)-(l%3:ℕ)/3))≤
      Q (t*((a:ℝ)-(l%3:ℕ)/3)) (t*((b:ℝ)-(l%3:ℕ)/3)) (t*((c:ℝ)-(l%3:ℕ)/3))
  rcases r with r|r|r
  · have H:=mul_le_mul_of_nonneg_left (lattice_zero a b c) (sq_nonneg t)
    rw [r]
    norm_num [residueIntercept,residueSlope,Q] at H ⊢
    nlinarith only [H]
  · have H:=mul_le_mul_of_nonneg_left (lattice_one a b c) (sq_nonneg t)
    rw [r]
    norm_num [residueIntercept,residueSlope,Q] at H ⊢
    nlinarith only [H]
  · have H:=mul_le_mul_of_nonneg_left (lattice_two a b c) (sq_nonneg t)
    rw [r]
    norm_num [residueIntercept,residueSlope,Q] at H ⊢
    nlinarith only [H]

theorem expect_sqNorm_centered {l:ℕ}(hl:0<l)(q:Law (Ground 3 l))(hq:IsPI q (fun _=>1/3)):
    expect q (fun S=>sqNorm (centeredOcc S 0) (centeredOcc S 1) (centeredOcc S 2))=2/(3*(l:ℝ)):=by
  unfold sqNorm
  simp_rw [expect_fn_add,pow_two,centeredOcc_cov hl q hq]
  norm_num
  ring

theorem expect_R_centered {l:ℕ}(hl:0<l)(q:Law (Ground 3 l))(hq:IsPI q (fun _=>1/3))(s:ℝ):
    expect q (fun S=>R s (centeredOcc S 0) (centeredOcc S 1) (centeredOcc S 2))= -(7*s)/(36*(l:ℝ)):=by
  unfold R
  simp_rw [expect_fn_sub,expect_fn_scale,expect_fn_add,pow_two,centeredOcc_cov hl q hq,centeredOcc_mean hl q hq]
  norm_num [show (0:Fin 3)≠1 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide]
  ring

theorem expect_P_centered {l:ℕ}(hl:0<l)(q:Law (Ground 3 l))(hq:IsPI q (fun _=>1/3)):
    expect q (fun S=>P (centeredOcc S 0) (centeredOcc S 1) (centeredOcc S 2))=
      19/27+49/(486*(l:ℝ))-expect q coverage:=by
  have H:=coverage_third_expect hl q hq
  unfold P
  rw [expect_fn_sub,expect_fn_add,expect_fn_scale,expect_fn_scale]
  simp_rw [expect_fn_add,pow_two,centeredOcc_cov hl q hq]
  norm_num [show (0:Fin 3)≠1 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide]
  change 49/324*(2/(9*(l:ℝ))+2/(9*(l:ℝ))+2/(9*(l:ℝ)))-
    expect q thirdOcc=_
  rw [H]
  ring

#print axioms centeredOcc_lattice
#print axioms residue_grid
#print axioms expect_R_centered
#print axioms expect_P_centered
end
end MathProofs.CorrelationGapBlock
