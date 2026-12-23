import MathProofs.CorrelationGapFiniteLowMassExtremizers

namespace MathProofs.CorrelationGapFinite
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem hit_mono_set {A B : Finset I} (hAB : A⊆B) (S : Bundle I) : hit A S≤hit B S := by
  unfold hit
  split
  next H =>
    obtain ⟨i,hi,hs⟩ := H
    rw [if_pos ⟨i,hAB hi,hs⟩]
  next => split <;> norm_num

/-- Local hit information suffices, allowing a bonus at a designated element. -/
theorem weighted_hit_with_bonus {q : Law I} {x : I → ℝ} {r d : ℝ}
    (hq : ∀ S,0≤q S) (A : Finset I) (j : I) (hj : j∈A)
    (nh : ∀ B : Finset I, B⊆A →
      r*(∑ l∈B,x l)+(if j∈B then d else 0)≤expect q (hit B))
    (weights : I → ℝ) (f : Bundle I → ℝ)
    (good : ∀ i∈A,0≤weights i) (nonneg : ∀ S,0≤f S)
    (dominates : ∀ S i, i∈A → S i=true → weights i≤f S) :
    r*(∑ i∈A,x i*weights i)+d*weights j≤expect q f := by
  classical
  let y : I → ℝ := fun i => if i∈A then r*x i+(if i=j then d else 0) else 0
  have mass (B : Finset I) :
      (∑ i∈B,y i)=r*(∑ i∈B∩A,x i)+(if j∈B∩A then d else 0) := by
    unfold y
    rw [← Finset.sum_filter]
    simp only [Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    rw [Finset.sum_ite_eq']
    simp [and_comm]
  have hb (B : Finset I) : (1:ℝ)*(∑ i∈B,y i)≤expect q (hit B) := by
    rw [one_mul,mass]
    refine (nh (B∩A) (Finset.inter_subset_right)).trans ?_
    unfold expect
    exact Finset.sum_le_sum (fun S _ => mul_le_mul_of_nonneg_left
      (hit_mono_set Finset.inter_subset_left S) (hq S))
  have H := weighted_hit_lower hq hb A weights f good nonneg dominates
  rw [one_mul] at H
  convert H using 1
  calc
    _ = (∑ l∈A,(r*x l)*weights l)+(if j∈A then d*weights j else 0) := by
      rw [if_pos hj,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = ∑ l∈A,y l*weights l := by
      symm
      trans ∑ l∈A, ((r*x l)*weights l+(if l=j then d*weights l else 0))
      · apply Finset.sum_congr rfl
        intro l h
        by_cases e : l=j <;> simp [y,h,hj,e,add_mul]
      · rw [Finset.sum_add_distrib]
        congr 1
        simp_rw [show ∀ l : I, (if l=j then d*weights l else 0)=
          (if l=j then d*weights j else 0) by intro l; split <;> simp_all]
        rw [Finset.sum_ite_eq']

/-- Quantitative upper-layer slack from any positive bound on proper-hit slack.
The lower singleton can be any active element, not necessarily the smallest. -/
theorem singleton_stability_of_hit_bonus (x : I → ℝ) (k : I) {t d : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ l,0≤x l ∧ x l≤t)
    (s0 : 0<total x) (s1 : total x≤1)
    {f : Bundle I → ℝ} (hf : Admissible f) {i j : I}
    (lt : f (single i)<f (single j))
    (bonus : ∀ C : Finset I, i∉C → j∈C →
      retained (total x) t*(∑ l∈C,x l)+d≤expect (maxDilutedLaw x t) (hit C)) :
    retained (total x) t*(∑ l,x l*f (single l)) + d*(f (single j)-f (single i)) ≤
      expect (maxDilutedLaw x t) f := by
  let q := maxDilutedLaw x t
  let r := retained (total x) t
  let b := f (single i)
  let A := Finset.univ.filter fun l => b<f (single l)
  let lo (S : Bundle I) := min (f S) b
  let hi (S : Bundle I) := max (f S-b) 0
  have b0 : 0≤b := hf.1 _
  have hq := (fixed_marginal_uniform_witness x k ht hk hx s0 s1).1
  have hb (C : Finset I) : r*(∑ l∈C,x l)≤expect q (hit C) :=
    maxDiluted_hit_bound x k ht hk hx s0 C
  have jm : j∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ j,lt⟩
  have im : i∉A := by simp [A,b]
  have mono (S : Bundle I) (l : I) (h : S l=true) : f (single l)≤f S := by
    apply hf.2.1 _ _
    intro m hm
    have e : m=l := by simpa [single] using hm
    rwa [e]
  have L := weighted_hit_lower hq.toHasMarginals.nonneg hb Finset.univ
    (fun l => min (f (single l)) b) lo
    (fun l _ => le_min (hf.1 _) b0)
    (fun S => le_min (hf.1 S) b0)
    (fun S l _ h => min_le_min_right _ (mono S l h))
  have hb' (C : Finset I) (sub : C⊆A) :
      r*(∑ l∈C,x l)+(if j∈C then d else 0)≤expect q (hit C) := by
    by_cases jC : j∈C
    · rw [if_pos jC]
      exact bonus C (fun iC=>im (sub iC)) jC
    · simpa [jC] using hb C
  have U := weighted_hit_with_bonus hq.toHasMarginals.nonneg A j jm hb'
    (fun l => f (single l)-b) hi
    (fun l hl => sub_nonneg.mpr (Finset.mem_filter.mp hl).2.le)
    (fun _ => le_max_right _ _)
    (fun S l _ h => (sub_le_sub_right (mono S l h) b).trans (le_max_left _ _))
  have hw : (∑ l,x l*f (single l)) =
      (∑ l,x l*min (f (single l)) b)+(∑ l∈A,x l*(f (single l)-b)) := by
    rw [show (∑ l∈A,x l*(f (single l)-b)) = ∑ l,x l*max (f (single l)-b) 0 from by
      unfold A
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hb : b<f (single l)
      · rw [if_pos hb,max_eq_left (sub_nonneg.mpr hb.le)]
      · rw [if_neg hb,max_eq_right (sub_nonpos.mpr (not_lt.mp hb)),mul_zero]]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [← mul_add]
    by_cases ht : b ≤ f (single l)
    · rw [min_eq_right ht,max_eq_left (sub_nonneg.mpr ht)]
      ring
    · have h := (not_le.mp ht).le
      rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
  have hg : (fun S => lo S+hi S)=f := by
    funext S
    by_cases h : b≤f S
    · change min (f S) b+max (f S-b) 0=_
      rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
      ring
    · have hn := (not_le.mp h).le
      change min (f S) b+max (f S-b) 0=_
      rw [min_eq_left hn,max_eq_right (sub_nonpos.mpr hn),add_zero]
  have H := expect_obj_add_layer q lo hi
  rw [hg] at H
  change r*(∑ l,x l*f (single l))+d*(f (single j)-b)≤expect q f
  rw [hw,mul_add,H]
  linarith only [L,U]

#print axioms weighted_hit_with_bonus
#print axioms singleton_stability_of_hit_bonus
end
end MathProofs.CorrelationGapFinite
