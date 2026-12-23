import MathProofs.CorrelationGapFiniteLowMassEnvelope

namespace MathProofs.CorrelationGapFinite
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

def orAll (S : Bundle I) : ℝ := hit Finset.univ S

theorem orAll_empty : orAll (empty : Bundle I)=0 := by simp [orAll,hit,empty]

theorem orAll_single (i : I) : orAll (single i)=1 :=
  hit_eq_one_of (Finset.mem_univ i) (by simp [single])

theorem orAll_le_one (S : Bundle I) : orAll S≤1 := by
  unfold orAll hit
  split <;> norm_num

theorem orAll_eq_zero {S : Bundle I} (h : ¬∃ i,S i=true) : S=empty := by
  funext i
  cases e:S i
  · exact rfl
  · exact (h ⟨i,e⟩).elim

theorem orAll_admissible : Admissible (orAll (I:=I)) := by
  refine ⟨fun S => hit_nonneg _ S,?_,?_⟩
  · intro S T h
    by_cases p : ∃ i,S i=true
    · obtain ⟨i,hi⟩ := p
      rw [show orAll S=1 from hit_eq_one_of (Finset.mem_univ i) hi,
        show orAll T=1 from hit_eq_one_of (Finset.mem_univ i) (h i hi)]
    · rw [orAll_eq_zero p,orAll_empty]; exact hit_nonneg _ T
  · intro S T
    by_cases hs : ∃ i,S i=true
    · by_cases ht : ∃ i,T i=true
      · obtain ⟨i,hi⟩ := hs; obtain ⟨j,hj⟩ := ht
        rw [show orAll S=1 from hit_eq_one_of (Finset.mem_univ i) hi,
          show orAll T=1 from hit_eq_one_of (Finset.mem_univ j) hj]
        exact add_le_add (orAll_le_one _) (orAll_le_one _)
      · rw [orAll_eq_zero ht]
        rw [show union S empty=S from funext (fun i => by simp [union,empty]),
          show inter S empty=empty from funext (fun i => by simp [inter,empty]),
          orAll_empty,add_zero]
    · rw [orAll_eq_zero hs]
      rw [show union empty T=T from funext (fun i => by simp [union,empty]),
        show inter empty T=empty from funext (fun i => by simp [inter,empty]),
        orAll_empty,add_zero,zero_add]

theorem orAll_point_bound (k : I) (S : Bundle I) :
    orAll S ≤ bit (S k) +
      ∑ i ∈ Finset.univ.erase k, (bit (S i)-bit (S k && S i)) := by
  cases hk : S k
  · by_cases hs : ∃ i,S i=true
    · obtain ⟨i,hi⟩ := hs
      have ne : i≠k := by rintro rfl; rw [hk] at hi; contradiction
      have lb : (1:ℝ)≤∑ j∈Finset.univ.erase k,bit (S j) := by
        have h := Finset.single_le_sum (f:=fun j => bit (S j))
          (fun j _ => by cases he:S j <;> simp [bit,he])
          (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ i⟩)
        simpa [bit,hi] using h
      simpa [hk,bit,show orAll S=1 from hit_eq_one_of (Finset.mem_univ i) hi] using lb
    · rw [orAll_eq_zero hs]; simp [empty,bit,orAll_empty]
  · have h := orAll_le_one S
    simpa [hk,bit] using h

theorem expect_obj_add (q : Law I) (f g : Bundle I → ℝ) :
    expect q (fun S => f S+g S)=expect q f+expect q g := by
  unfold expect; simp only [mul_add,Finset.sum_add_distrib]

theorem expect_obj_sub (q : Law I) (f g : Bundle I → ℝ) :
    expect q (fun S => f S-g S)=expect q f-expect q g := by
  unfold expect; simp only [mul_sub,Finset.sum_sub_distrib]

theorem expect_obj_sum (q : Law I) (A : Finset I) (f : I → Bundle I → ℝ) :
    expect q (fun S => ∑ i∈A,f i S)=∑ i∈A,expect q (f i) := by
  unfold expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem orAll_upper_pi {x : I → ℝ} (k : I) {q : Law I} (hq : IsPI q x) :
    expect q orAll ≤ total x-x k*(total x-x k) := by
  have H := Finset.sum_le_sum (s:=(Finset.univ : Finset (Bundle I))) fun S _ =>
    mul_le_mul_of_nonneg_left (orAll_point_bound k S) (hq.toHasMarginals.nonneg S)
  change expect q orAll ≤ expect q (fun S => bit (S k)+
    ∑ i ∈ Finset.univ.erase k,(bit (S i)-bit (S k && S i))) at H
  rw [expect_obj_add,expect_obj_sum] at H
  simp_rw [expect_obj_sub] at H
  change expect q orAll ≤ marginal q k+
    ∑ i ∈ Finset.univ.erase k,(marginal q i-pairMoment q k i) at H
  simp_rw [hq.toHasMarginals.first] at H
  have hS : (∑ i ∈ Finset.univ.erase k,x i)=total x-x k := by
    have h := Finset.sum_erase_add _ x (Finset.mem_univ k)
    unfold total
    linarith only [h]
  have hpair : (∑ i ∈ Finset.univ.erase k,(x i-pairMoment q k i)) =
      (∑ i ∈ Finset.univ.erase k,(x i-x k*x i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hq.pair k i (Finset.ne_of_mem_erase hi).symm]
  rw [hpair,Finset.sum_sub_distrib,← Finset.mul_sum,hS] at H
  linarith only [H]

def singletonCompletion (x : I → ℝ) : Law I :=
  fun S => pointMix x S+(1-total x)*dirac empty S

theorem singletonCompletion_marginals (x : I → ℝ) (hx : ∀ i,0≤x i) (hs : total x≤1) :
    HasMarginals (singletonCompletion x) x := by
  refine ⟨?_,?_,?_⟩
  · intro S
    exact add_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hx i) (dirac_nonneg _ _)))
      (mul_nonneg (sub_nonneg.mpr hs) (dirac_nonneg _ _))
  · rw [← expect_const_one]
    unfold singletonCompletion
    rw [expect_add,expect_scale,expect_dirac,expect_pointMix]
    simp only [mul_one]
    change total x+(1-total x)=1
    ring
  · intro i
    rw [marginal]
    unfold singletonCompletion
    rw [expect_add,expect_scale,expect_dirac]
    change marginal (pointMix x) i+(1-total x)*bit (empty i)=x i
    rw [pointMix_marginal]
    simp [empty,bit]

theorem singletonCompletion_or (x : I → ℝ) : expect (singletonCompletion x) orAll=total x := by
  unfold singletonCompletion
  rw [expect_add,expect_scale,expect_dirac,expect_pointMix,orAll_empty]
  simp only [orAll_single,mul_one,mul_zero,add_zero,total]

/-- Sharp coefficient at every fixed low-total marginal vector. The OR
objective supplies the converse, so the coefficient cannot be improved. -/
theorem fixed_marginal_retention_iff (x : I → ℝ) (k : I) {t r : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ i,0≤x i ∧ x i≤t)
    (s0 : 0<total x) (s1 : total x≤1) :
    (∀ (f : Bundle I → ℝ) (p : Law I), Admissible f → HasMarginals p x →
      ∃ q, IsPI q x ∧ r*expect p f≤expect q f) ↔ r≤retained (total x) t := by
  constructor
  · intro H
    obtain ⟨q,hq,h⟩ := H orAll (singletonCompletion x) orAll_admissible
      (singletonCompletion_marginals x (fun i => (hx i).1) s1)
    rw [singletonCompletion_or] at h
    have u := orAll_upper_pi k hq
    rw [hk] at u
    apply le_of_mul_le_mul_right _ s0
    calc
      r*total x ≤ total x-t*(total x-t) := h.trans u
      _ = retained (total x) t * total x := by
        unfold retained
        field_simp [s0.ne']
        <;> ring
  · intro hr f p hf hp
    obtain ⟨hq,hu⟩ := fixed_marginal_uniform_witness x k ht hk hx s0 s1
    have nonneg : 0≤expect p f :=
      Finset.sum_nonneg (fun S _ => mul_nonneg (hp.nonneg S) (hf.1 S))
    exact ⟨_,hq,(mul_le_mul_of_nonneg_right hr nonneg).trans (hu f hf p hp)⟩

#print axioms orAll_admissible
#print axioms orAll_upper_pi
#print axioms fixed_marginal_retention_iff
end
end MathProofs.CorrelationGapFinite
