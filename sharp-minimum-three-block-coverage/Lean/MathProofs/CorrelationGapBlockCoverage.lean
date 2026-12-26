import MathProofs.CorrelationGapFiniteLowMassCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000

abbrev Ground (m l:ℕ):=Fin m × Fin l
def occupancy {m l:ℕ}(S:Bundle (Ground m l))(i:Fin m):ℝ:=(∑ j:Fin l,bit (S (i,j)))/(l:ℝ)
def coverage {m l:ℕ}(S:Bundle (Ground m l)):ℝ:=1-∏ i:Fin m,(1-occupancy S i)
def featureHit {m l:ℕ}(j:Fin m→Fin l)(S:Bundle (Ground m l)):ℝ:=
  if ∃ i:Fin m,S (i,j i)=true then 1 else 0

theorem bit_bounds (b:Bool):0≤bit b ∧ bit b≤1:=by cases b <;> norm_num [bit]
theorem bit_product (a b:Bool):bit a*bit b=bit (a&&b):=by cases a <;> cases b <;> norm_num [bit]
theorem occupancy_bounds {m l:ℕ}(hl:0<l)(S:Bundle (Ground m l))(i:Fin m):
    0≤occupancy S i ∧ occupancy S i≤1:=by
  have lp:0<(l:ℝ):=by exact_mod_cast hl
  unfold occupancy
  constructor
  · exact div_nonneg (sum_nonneg fun j _=>(bit_bounds (S (i,j))).1) lp.le
  · apply (div_le_one lp).mpr
    calc
      _≤∑ j:Fin l,(1:ℝ):=sum_le_sum (fun j _=>(bit_bounds (S (i,j))).2)
      _=_:=by simp

theorem featureHit_admissible {m l:ℕ}(j:Fin m→Fin l):Admissible (featureHit j):=by
  classical
  refine ⟨?_,?_,?_⟩
  · intro S;unfold featureHit;split <;> norm_num
  · intro S T ST
    unfold featureHit
    by_cases H:∃ i:Fin m,S (i,j i)=true
    · obtain ⟨i,hi⟩:=H
      rw [if_pos ⟨i,hi⟩,if_pos ⟨i,ST (i,j i) hi⟩]
    · rw [if_neg H]
      split <;> norm_num
  · intro S T
    unfold featureHit
    by_cases HS:∃ i:Fin m,S (i,j i)=true
    · by_cases HT:∃ i:Fin m,T (i,j i)=true
      · rw [if_pos HS,if_pos HT]
        split <;> split <;> norm_num
      · have HI:¬∃ i:Fin m,(inter S T) (i,j i)=true:=by
          rintro ⟨i,hi⟩
          apply HT
          exact ⟨i,(Bool.and_eq_true_iff.mp hi).2⟩
        rw [if_pos HS,if_neg HT,if_neg HI]
        split <;> norm_num
    · by_cases HT:∃ i:Fin m,T (i,j i)=true
      · have HI:¬∃ i:Fin m,(inter S T) (i,j i)=true:=by
          rintro ⟨i,hi⟩
          apply HS
          exact ⟨i,(Bool.and_eq_true_iff.mp hi).1⟩
        rw [if_neg HS,if_pos HT,if_neg HI]
        split <;> norm_num
      · have HU:¬∃ i:Fin m,(union S T) (i,j i)=true:=by
          rintro ⟨i,hi⟩
          rcases Bool.or_eq_true_iff.mp hi with h|h
          · exact HS ⟨i,h⟩
          · exact HT ⟨i,h⟩
        have HI:¬∃ i:Fin m,(inter S T) (i,j i)=true:=by
          rintro ⟨i,hi⟩
          exact HS ⟨i,(Bool.and_eq_true_iff.mp hi).1⟩
        rw [if_neg HS,if_neg HT,if_neg HU,if_neg HI] <;> norm_num

theorem feature_miss_product {m l:ℕ}(j:Fin m→Fin l)(S:Bundle (Ground m l)):
    featureHit j S=1-∏ i:Fin m,(1-bit (S (i,j i))):=by
  classical
  unfold featureHit
  by_cases H:∃ i:Fin m,S (i,j i)=true
  · obtain ⟨i,hi⟩:=H
    rw [if_pos ⟨i,hi⟩,prod_eq_zero (mem_univ i) (by simp [bit,hi]),sub_zero]
  · rw [if_neg H]
    have P:(∏ i:Fin m,(1-bit (S (i,j i))))=1:=by
      apply prod_eq_one
      intro i _
      have h:S (i,j i)≠true:=fun h=>H ⟨i,h⟩
      simp [bit,h]
    rw [P,sub_self]

theorem coverage_eq_feature_average {m l:ℕ}(hl:0<l)(S:Bundle (Ground m l)):
    coverage S=(∑ j:Fin m→Fin l,featureHit j S)/(l:ℝ)^m:=by
  classical
  have lp:0<(l:ℝ):=by exact_mod_cast hl
  have E:∀ i:Fin m,1-occupancy S i=(∑ j:Fin l,(1-bit (S (i,j))))/(l:ℝ):=by
    intro i
    unfold occupancy
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    field_simp [lp.ne'] <;> ring
  unfold coverage
  simp_rw [E,feature_miss_product]
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,Fintype.prod_sum]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  field_simp [lp.ne'] <;> ring

theorem block_coverage_admissible {m l:ℕ}(hl:0<l):Admissible (coverage (m:=m) (l:=l)):=by
  have lp:0<(l:ℝ):=by exact_mod_cast hl
  have den:0<(l:ℝ)^m:=pow_pos lp _
  refine ⟨?_,?_,?_⟩
  · intro S;rw [coverage_eq_feature_average hl];exact div_nonneg (sum_nonneg fun j _=>(featureHit_admissible j).1 S) den.le
  · intro S T H;rw [coverage_eq_feature_average hl,coverage_eq_feature_average hl]
    exact div_le_div_of_nonneg_right (sum_le_sum fun j _=>(featureHit_admissible j).2.1 S T H) den.le
  · intro S T
    simp_rw [coverage_eq_feature_average hl,←add_div,←sum_add_distrib]
    apply div_le_div_of_nonneg_right _ den.le
    exact sum_le_sum (fun j _=>(featureHit_admissible j).2.2 S T)

theorem coverage_le_one {m l:ℕ}(hl:0<l)(S:Bundle (Ground m l)):coverage S≤1:=by
  unfold coverage
  exact sub_le_self _ (prod_nonneg fun i _=>sub_nonneg.mpr (occupancy_bounds hl S i).2)

def fullBlock {m l:ℕ}(i:Fin m):Bundle (Ground m l):=fun a=>decide (a.1=i)
def blockLaw (m l:ℕ):Law (Ground m l):=fun S=>∑ i:Fin m,(1/(m:ℝ))*dirac (fullBlock i) S

theorem blockLaw_expect {m l:ℕ}(f:Bundle (Ground m l)→ℝ):
    expect (blockLaw m l) f=(1/(m:ℝ))*(∑ i:Fin m,f (fullBlock i)):=by
  unfold expect blockLaw
  simp_rw [sum_mul]
  rw [sum_comm]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [←expect_dirac (fullBlock i) f]
  unfold expect
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  ring

theorem blockLaw_marginals {m l:ℕ}(hm:0<m):HasMarginals (blockLaw m l) (fun _=>1/(m:ℝ)):=by
  classical
  have mp:0<(m:ℝ):=by exact_mod_cast hm
  refine ⟨?_,?_,?_⟩
  · intro S
    apply sum_nonneg
    intro i _
    exact mul_nonneg (by positivity) (dirac_nonneg _ _)
  · rw [←expect_const_one,blockLaw_expect]
    simp
    field_simp [mp.ne']
  · intro a
    unfold marginal
    rw [blockLaw_expect]
    have E:(∑ i:Fin m,bit (fullBlock (l:=l) i a))=1:=by
      simp [fullBlock,bit]
    rw [E,mul_one]

theorem blockLaw_coverage_one {m l:ℕ}(hm:0<m)(hl:0<l):expect (blockLaw m l) coverage=1:=by
  have mp:0<(m:ℝ):=by exact_mod_cast hm
  have lp:0<(l:ℝ):=by exact_mod_cast hl
  rw [blockLaw_expect]
  have C:∀ i:Fin m,coverage (fullBlock (l:=l) i)=1:=by
    intro i
    have H:occupancy (fullBlock (l:=l) i) i=1:=by
      unfold occupancy fullBlock
      simp [bit,lp.ne']
    unfold coverage
    rw [prod_eq_zero (mem_univ i) (by rw [H,sub_self]),sub_zero]
  simp_rw [C]
  simp
  field_simp [mp.ne']

#print axioms block_coverage_admissible
#print axioms blockLaw_marginals
#print axioms blockLaw_coverage_one
end
end MathProofs.CorrelationGapBlock
