import MathProofs.CorrelationGapFiniteLowMassWitness

namespace MathProofs.CorrelationGapFinite
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

def total (x : I → ℝ) : ℝ := ∑ i,x i
def retained (s t : ℝ) : ℝ := 1-t+t^2/s

theorem maxDiluted_hit_bound (x : I → ℝ) (k : I) {t : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ i,0≤x i ∧ x i≤t)
    (s0 : 0<total x) (A : Finset I) :
    retained (total x) t*(∑ i∈A,x i) ≤ expect (maxDilutedLaw x t) (hit A) := by
  let a : ℝ := ∑ i∈A,x i
  let s := total x
  let y : I → ℝ := fun i => x i/t
  have ha : 0≤a := Finset.sum_nonneg (fun i _ => (hx i).1)
  have has : a≤s := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
    (fun i _ _ => (hx i).1)
  have hy (i : I) : 0≤y i ∧ y i≤1 := ⟨div_nonneg (hx i).1 ht.le,(div_le_one ht).mpr (hx i).2⟩
  change retained s t*a ≤ _
  rw [maxDiluted_hit]
  change retained s t*a ≤ t^2*(1-∏ i∈A,(1-y i))+(1-t)*a
  by_cases hitK : k∈A
  · have hyk : y k=1 := by dsimp [y]; rw [hk,div_self ht.ne']
    have pe : (∏ i∈A,(1-y i))=0 :=
      Finset.prod_eq_zero hitK (by rw [hyk,sub_self])
    rw [pe,sub_zero,mul_one]
    have hdiv : a/s≤1 := (div_le_one s0).mpr has
    calc
      _ = t^2*(a/s)+(1-t)*a := by unfold retained; ring
      _ ≤ _ := add_le_add_right (by simpa using mul_le_mul_of_nonneg_left hdiv (sq_nonneg t)) _
  · have hAs : t+a≤s := by
      have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert k A))
        (fun i _ _ => (hx i).1)
      rw [Finset.sum_insert hitK,hk] at h
      exact h
    have hsum : (∑ i∈A,y i)=a/t := by simp only [y,a,div_eq_mul_inv,Finset.sum_mul]
    have hu := product_union_lower y hy A
    rw [hsum] at hu
    have hta : 0<t+a := add_pos_of_pos_of_nonneg ht ha
    have d : (a/t)/(1+a/t)=a/(t+a) := by
      have hh : 1+a/t=(t+a)/t := by field_simp [ht.ne'] <;> ring
      rw [hh]
      field_simp [ht.ne',hta.ne']
    rw [d] at hu
    have lower : a/s≤1-∏ i∈A,(1-y i) :=
      (div_le_div_of_nonneg_left ha hta hAs).trans hu
    calc
      _ = t^2*(a/s)+(1-t)*a := by unfold retained; ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left lower (sq_nonneg t)) _

/-- One pairwise-independent distribution works for every nonnegative
monotone submodular objective, with an explicit fixed-marginal factor. -/
theorem fixed_marginal_uniform_witness (x : I → ℝ) (k : I) {t : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ i,0≤x i ∧ x i≤t)
    (s0 : 0<total x) (s1 : total x≤1) :
    IsPI (maxDilutedLaw x t) x ∧
    ∀ f : Bundle I → ℝ, Admissible f → ∀ p : Law I, HasMarginals p x →
      retained (total x) t*expect p f≤expect (maxDilutedLaw x t) f := by
  let s := total x
  have ts : t≤s := by rw [← hk]; exact Finset.single_le_sum (fun i _ => (hx i).1) (Finset.mem_univ k)
  have t1 : t≤1 := ts.trans s1
  have hq := maxDiluted_pi x ht t1 hx (show (∑ i,x i)≤1+t by
    change s≤1+t; linarith only [s1,ht])
  refine ⟨hq,?_⟩
  intro f hf p hp
  have r0 : 0≤retained s t :=
    add_nonneg (sub_nonneg.mpr t1) (div_nonneg (sq_nonneg _) s0.le)
  have ht2 : t^2/s≤t := (div_le_iff₀ s0).mpr (by nlinarith only [ts,ht,mul_nonneg ht.le (sub_nonneg.mpr ts)])
  have r1 : retained s t≤1 := by unfold retained; linarith only [ht2]
  have h := compare_of_hit r0 hp hq.toHasMarginals
    (maxDiluted_hit_bound x k ht hk hx s0)
    (fun S => f S-f empty) (normalized_admissible hf) (by simp)
  rw [expect_shift _ _ hp,expect_shift _ _ hq.toHasMarginals] at h
  have e := mul_nonneg (sub_nonneg.mpr r1) (hf.1 empty)
  nlinarith only [h,e]

#print axioms maxDiluted_hit_bound
#print axioms fixed_marginal_uniform_witness
end
end MathProofs.CorrelationGapFinite
