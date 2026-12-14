import MathProofs.CorrelationGapFiniteLowMassEnvelope

namespace MathProofs.CorrelationGapFinite
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem product_union_lower_strict (y : I → ℝ) (hy : ∀ i,0≤y i ∧ y i≤1)
    (A : Finset I) (witness : ∃ i∈A,0<y i) :
    (∑ i∈A,y i)/(1+∑ i∈A,y i) < 1-∏ i∈A,(1-y i) := by
  obtain ⟨i,hi,yi⟩ := witness
  let B := A.erase i
  let P : ℝ := ∏ j∈B,(1-y j)
  let b : ℝ := ∑ j∈B,y j
  have hp : 0≤P := Finset.prod_nonneg (fun j _ => sub_nonneg.mpr (hy j).2)
  have hb : 0≤b := Finset.sum_nonneg (fun j _ => (hy j).1)
  have hsum : (∑ j∈A,y j)=y i+b := by
    have e := Finset.sum_erase_add A y hi
    change (∑ j∈A,y j)=y i+b
    -- Work in the direction in which the erase identity is stated.
    simpa only [add_comm] using e.symm
  have hprod : (∏ j∈A,(1-y j))=(1-y i)*P :=
    (Finset.mul_prod_erase A (fun j => 1-y j) hi).symm
  rw [hsum,hprod,div_lt_iff₀ (by linarith only [yi,hb])]
  have ih : P*(1+b)≤1 := product_failure_times_one_add_sum y hy B
  have m : ((1-y i)*P)*(1+(y i+b))<1 := by
    by_cases z : P=0
    · simp [z]
    · have hP : 0<P := lt_of_le_of_ne hp (Ne.symm z)
      have he : (1-y i)*(1+(y i+b))<1+b := by
        nlinarith only [sq_pos_of_pos yi,mul_nonneg yi.le hb]
      calc
        _ = P*((1-y i)*(1+(y i+b))) := by ring
        _ < P*(1+b) := mul_lt_mul_of_pos_left he hP
        _ ≤ 1 := ih
  nlinarith only [m]

theorem maxDiluted_hit_strict (x : I → ℝ) (k : I) {t : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ i,0≤x i ∧ x i≤t)
    (s0 : 0<total x) (A : Finset I)
    (proper : (∑ i∈A,x i)<total x) (witness : ∃ i∈A,0<x i) :
    retained (total x) t*(∑ i∈A,x i) < expect (maxDilutedLaw x t) (hit A) := by
  let a : ℝ := ∑ i∈A,x i
  let s := total x
  let y : I → ℝ := fun i => x i/t
  have ha : 0≤a := Finset.sum_nonneg (fun i _ => (hx i).1)
  have hy (i : I) : 0≤y i ∧ y i≤1 := ⟨div_nonneg (hx i).1 ht.le,(div_le_one ht).mpr (hx i).2⟩
  change retained s t*a < _
  rw [maxDiluted_hit]
  change retained s t*a < t^2*(1-∏ i∈A,(1-y i))+(1-t)*a
  by_cases hitK : k∈A
  · have hyk : y k=1 := by dsimp [y]; rw [hk,div_self ht.ne']
    have pe : (∏ i∈A,(1-y i))=0 :=
      Finset.prod_eq_zero hitK (by rw [hyk,sub_self])
    rw [pe,sub_zero,mul_one]
    have hdiv : a/s<1 := (div_lt_one s0).mpr proper
    calc
      _ = t^2*(a/s)+(1-t)*a := by unfold retained; ring
      _ < _ := add_lt_add_right (by simpa using mul_lt_mul_of_pos_left hdiv (sq_pos_of_pos ht)) _
  · have hAs : t+a≤s := by
      have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert k A))
        (fun i _ _ => (hx i).1)
      rw [Finset.sum_insert hitK,hk] at h
      exact h
    have w : ∃ i∈A,0<y i := by
      obtain ⟨i,hi,hh⟩ := witness
      exact ⟨i,hi,div_pos hh ht⟩
    have hsum : (∑ i∈A,y i)=a/t := by simp only [y,a,div_eq_mul_inv,Finset.sum_mul]
    have hu := product_union_lower_strict y hy A w
    rw [hsum] at hu
    have hta : 0<t+a := add_pos_of_pos_of_nonneg ht ha
    have d : (a/t)/(1+a/t)=a/(t+a) := by
      have hh : 1+a/t=(t+a)/t := by field_simp [ht.ne'] <;> ring
      rw [hh]
      field_simp [ht.ne',hta.ne']
    rw [d] at hu
    have lower : a/s<1-∏ i∈A,(1-y i) :=
      (div_le_div_of_nonneg_left ha hta hAs).trans_lt hu
    calc
      _ = t^2*(a/s)+(1-t)*a := by unfold retained; ring
      _ < _ := add_lt_add_right (mul_lt_mul_of_pos_left lower (sq_pos_of_pos ht)) _

#print axioms product_union_lower_strict
#print axioms maxDiluted_hit_strict
end
end MathProofs.CorrelationGapFinite
