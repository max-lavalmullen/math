import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace MathProofs.CorrelationGapBlock
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {I:Type*}[DecidableEq I]

/-- At fixed mean c, the product of misses is within half the squared
spread of its balanced value. The coefficient is dimension independent.
Proof by a finite equalization step, not an asymptotic expansion. -/
theorem product_variance_lower (A:Finset I)(x:I→ℝ)(c:ℝ)
    (c0:0≤c)(c1:c≤1)(hx:∀ i∈A,0≤x i ∧ x i≤1)
    (mass:∑ i∈A,x i=(A.card:ℝ)*c):
    (1-c)^A.card-(∏ i∈A,(1-x i))≤(∑ i∈A,(x i-c)^2)/2:=by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A x with
  | h n ih =>
    by_cases same:∀ i∈A,x i=c
    · have P:(∏ i∈A,(1-x i))=(1-c)^A.card:=by
        rw [←prod_const]
        exact prod_congr rfl (fun i hi=>by rw [same i hi])
      have S:(∑ i∈A,(x i-c)^2)=0:=by
        apply sum_eq_zero
        intro i hi
        rw [same i hi,sub_self];norm_num
      rw [P,S,hcard];norm_num
    · push_neg at same
      obtain ⟨k,hk,hkc⟩:=same
      have lowhigh: (∃ i∈A,x i<c) ∧ (∃ j∈A,c<x j):=by
        rcases lt_or_gt_of_ne hkc with h|h
        · refine ⟨⟨k,hk,h⟩,?_⟩
          by_contra! H
          have L:∑ i∈A,x i<∑ i∈A,c:=sum_lt_sum (fun i hi=>H i hi) ⟨k,hk,h⟩
          rw [mass,sum_const,nsmul_eq_mul] at L
          linarith
        · refine ⟨?_,⟨k,hk,h⟩⟩
          by_contra! H
          have L:∑ i∈A,c<∑ i∈A,x i:=sum_lt_sum (fun i hi=>H i hi) ⟨k,hk,h⟩
          rw [mass,sum_const,nsmul_eq_mul] at L
          linarith
      obtain ⟨⟨i,hi,il⟩,⟨j,hj,jh⟩⟩:=lowhigh
      have ij:i≠j:=by intro E;rw [E] at il;linarith
      let B:=A.erase i
      let C:=B.erase j
      have jB:j∈B:=mem_erase.mpr ⟨ij.symm,hj⟩
      let z:I→ℝ:=fun k=>if k=j then x i+x j-c else x k
      have zj:z j=x i+x j-c:=by simp [z]
      have zB:∀ k∈B,0≤z k ∧ z k≤1:=by
        intro k hk
        by_cases H:k=j
        · subst k
          rw [zj]
          constructor <;> linarith only [(hx i hi).1,(hx j hj).2,il,jh]
        · simpa [z,H] using hx k (mem_of_mem_erase hk)
      have eqC:∀ k∈C,z k=x k:=by intro k hk;exact if_neg (ne_of_mem_erase hk)
      have nc:B.card<n:=by rw [←hcard];exact card_erase_lt_of_mem hi
      have Bc:B.card+1=A.card:=by dsimp [B];rw [card_erase_of_mem hi];have hA:=card_pos.mpr ⟨i,hi⟩;omega
      have Bmass:∑ k∈B,z k=(B.card:ℝ)*c:=by
        have S1:(∑ k∈B,x k)+x i=∑ k∈A,x k:=sum_erase_add A x hi
        have S2:(∑ k∈C,x k)+x j=∑ k∈B,x k:=sum_erase_add B x jB
        have S3:(∑ k∈C,z k)+z j=∑ k∈B,z k:=sum_erase_add B z jB
        have S4:∑ k∈C,z k=∑ k∈C,x k:=sum_congr rfl eqC
        rw [S4,zj] at S3
        have castB:(B.card:ℝ)+1=A.card:=by exact_mod_cast Bc
        linarith only [mass,S1,S2,S3,show (A.card:ℝ)*c=(B.card:ℝ)*c+c by rw [←castB];ring]
      have IH:=ih B.card nc B z zB Bmass rfl
      have Pold:(∏ k∈A,(1-x k))=(∏ k∈C,(1-x k))*((1-x j)*(1-x i)):=by
        rw [←prod_erase_mul A _ hi,←prod_erase_mul B _ jB]
        ring
      have Pnew:(∏ k∈B,(1-z k))=(∏ k∈C,(1-x k))*(1-z j):=by
        rw [←prod_erase_mul B _ jB]
        congr 1
        exact prod_congr rfl (fun k hk=>by rw [eqC k hk])
      have PC0:0≤∏ k∈C,(1-x k):=prod_nonneg (fun k hk=>sub_nonneg.mpr (hx k (mem_of_mem_erase (mem_of_mem_erase hk))).2)
      have PC1:(∏ k∈C,(1-x k))≤1:=by
        calc
          _≤∏ k∈C,(1:ℝ):=prod_le_prod (fun k hk=>sub_nonneg.mpr (hx k (mem_of_mem_erase (mem_of_mem_erase hk))).2)
            (fun k hk=>by linarith only [(hx k (mem_of_mem_erase (mem_of_mem_erase hk))).1])
          _=1:=by simp
      have diff:(1-c)*(∏ k∈B,(1-z k))-(∏ k∈A,(1-x k))=
          (∏ k∈C,(1-x k))*((c-x i)*(x j-c)):=by rw [Pold,Pnew,zj];ring
      have Sdiff:(∑ k∈A,(x k-c)^2)-(∑ k∈B,(z k-c)^2)=2*(c-x i)*(x j-c):=by
        have S1:=sum_erase_add A (fun k=>(x k-c)^2) hi
        have S2:=sum_erase_add B (fun k=>(x k-c)^2) jB
        have S3:=sum_erase_add B (fun k=>(z k-c)^2) jB
        have S4:(∑ k∈C,(z k-c)^2)=∑ k∈C,(x k-c)^2:=sum_congr rfl (fun k hk=>by rw [eqC k hk])
        dsimp only at S1 S2 S3
        rw [S4,zj] at S3
        linarith only [S1,S2,S3,show (x i-c)^2+(x j-c)^2-(x i+x j-c-c)^2=2*(c-x i)*(x j-c) by ring]
      have V0:0≤∑ k∈B,(z k-c)^2:=sum_nonneg (fun k _=>sq_nonneg _)
      have W:=mul_le_mul_of_nonneg_left IH (sub_nonneg.mpr c1)
      have W1:(1-c)*((∑ k∈B,(z k-c)^2)/2)≤(∑ k∈B,(z k-c)^2)/2:=by
        nlinarith only [mul_nonneg c0 V0]
      have P:(∏ k∈C,(1-x k))*((c-x i)*(x j-c))≤(c-x i)*(x j-c):=by
        simpa using mul_le_mul_of_nonneg_right PC1 (mul_nonneg (sub_nonneg.mpr il.le) (sub_nonneg.mpr jh.le))
      rw [←hcard,←Bc,pow_succ]
      nlinarith only [W,W1,P,diff,Sdiff]
#print axioms product_variance_lower
end
end MathProofs.CorrelationGapBlock
