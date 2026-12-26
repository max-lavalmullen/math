import MathProofs.CorrelationGapBlockBinaryStability
import MathProofs.CorrelationGapBlockCountWitness
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

def doubleOne (i:Fin 3):Bundle (Ground 3 1):=fun x=>decide (x.1≠i)
def binaryFar : Law (Ground 3 1):=fun S=>
  (1/3)*dirac empty S+(1/9)*dirac (single (0,0)) S+
  (1/9)*dirac (single (1,0)) S+(1/9)*dirac (single (2,0)) S+
  (1/9)*dirac (doubleOne 0) S+(1/9)*dirac (doubleOne 1) S+(1/9)*dirac (doubleOne 2) S

theorem binaryFar_expect (f:Bundle (Ground 3 1)→ℝ):
    expect binaryFar f=(1/3)*f empty+(1/9)*f (single (0,0))+
      (1/9)*f (single (1,0))+(1/9)*f (single (2,0))+
      (1/9)*f (doubleOne 0)+(1/9)*f (doubleOne 1)+(1/9)*f (doubleOne 2):=by
  unfold binaryFar
  simp only [expect_add,expect_scale,expect_dirac]

theorem binaryFar_PI:IsPI binaryFar (fun _=>1/3):=by
  constructor
  · constructor
    · intro S;unfold binaryFar dirac;split_ifs <;> norm_num
    · rw [←expect_const_one,binaryFar_expect];norm_num
    · rintro ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> unfold marginal <;> rw [binaryFar_expect] <;> norm_num [empty,single,doubleOne,bit,Fin.ext_iff] <;> decide
  · rintro ⟨i,j⟩ ⟨k,l⟩ hd
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
    all_goals first | contradiction | (unfold pairMoment;rw [binaryFar_expect];norm_num [empty,single,doubleOne,bit,Fin.ext_iff] <;> decide)

theorem binaryFar_coverage:expect binaryFar coverage=2/3:=by
  rw [binaryFar_expect]
  norm_num [coverage,occupancy,Fin.prod_univ_three,Fin.sum_univ_one,empty,single,doubleOne,bit]
  have E:({x ∈ ({0}:Finset (Fin 1)) | x=0}:Finset (Fin 1))={0}:=by decide
  rw [E]
  norm_num [Fin.ext_iff]

theorem binary_gap_cap (q:Law (Ground 3 1))(hq:IsPI q (fun _=>1/3)):
    0≤threeOpt 1-expect q coverage ∧ threeOpt 1-expect q coverage≤1/9:=by
  have H:∀S:Bundle (Ground 3 1),0 < q S→∃v,sortedBlockCounts S=binaryTypes v:=fun S _=>binary_all_types S
  have M:=countTypeMass_moments (by decide) q hq binaryTypes binaryTypes_inj H
  rcases M with ⟨A,B,C,D⟩
  norm_num [binaryTypes,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at A B C D
  let t:=countTypeMass q (0,1,1)
  have T:0 ≤ t:=countTypeMass_nonneg hq _
  have F3:countTypeMass q (1,1,1)=1/9-t/3:=by unfold t;linarith only [A,B,C,D]
  have NN:=countTypeMass_nonneg hq (1,1,1)
  rw [F3] at NN
  let z:Coeff:=⟨0,0,0,1,3⟩
  have E:=countTypeMass_regroup q hq binaryTypes binaryTypes_inj H (fun x=>z.R x.1 x.2.1 x.2.2)
  have G:expect q (fun S=>z.R (sortedBlockCounts S).1 (sortedBlockCounts S).2.1 (sortedBlockCounts S).2.2)=
      expect q (fun S=>z.R (rawVec S 0) (rawVec S 1) (rawVec S 2)):=by
    congr 1;funext S;unfold sortedBlockCounts;rw [sort_triple_poly];rfl
  rw [G,rawResidual_expect (by decide) z q hq] at E
  norm_num [binaryTypes,z,Coeff.R,poly,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at E
  have Gap:threeOpt 1-expect q coverage=t/3:=by rw [optimum_one];unfold t;linarith only [E]
  rw [Gap]
  constructor <;> linarith

theorem binary_sharp_distance_range (d:ℝ):
    (∃q:Law (Ground 3 1),IsPI q (fun _=>1/3)∧
      (∑i,|binaryMass q i-binaryOptMass i|)/2=d)↔0≤d∧d≤4/9:=by
  constructor
  · rintro ⟨q,hq,E⟩
    rw [binary_stability q hq] at E
    have H:=binary_gap_cap q hq
    constructor <;> linarith [H.1,H.2]
  · rintro ⟨hd,hD⟩
    let t:ℝ:=9*d/4
    have ht:0≤t:=by unfold t;positivity
    have hT:t≤1:=by unfold t;linarith
    let q:=mixLaw t lawOne binaryFar
    have hq:IsPI q (fun _=>1/3):=mix_PI t _ _ lawOne_PI binaryFar_PI ht hT
    refine ⟨q,hq,?_⟩
    rw [binary_stability q hq,optimum_one]
    unfold q
    rw [mix_expect,lawOne_coverage,binaryFar_coverage]
    unfold t
    ring

#print axioms binaryFar_PI
#print axioms binaryFar_coverage
#print axioms binary_gap_cap
#print axioms binary_sharp_distance_range
end
end MathProofs.CorrelationGapBlockGridReduction
