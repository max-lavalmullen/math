import MathProofs.CorrelationGapFiniteLowMassStrictHit

namespace MathProofs.CorrelationGapFinite
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem expect_objective_sub_hit (q : Law I) (f : Bundle I → ℝ) (b : ℝ) (A : Finset I) :
    expect q (fun S => f S-b*hit A S)=expect q f-b*expect q (hit A) := by
  unfold expect
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  ring

/-- Strict hitting at a threshold with positive lowest weight yields a
strict layer-cake bound. -/
theorem weighted_hit_lower_strict {q : Law I} {x : I → ℝ} {r : ℝ}
    (hq : ∀ S,0≤q S)
    (hitbound : ∀ A : Finset I, r*(∑ i∈A,x i)≤expect q (hit A))
    (A : Finset I) (hA : A.Nonempty) (weights : I → ℝ) (f : Bundle I → ℝ)
    (good : ∀ i∈A,0<weights i) (nonneg : ∀ S,0≤f S)
    (dominates : ∀ S i, i∈A → S i=true → weights i≤f S)
    (strict : r*(∑ i∈A,x i)<expect q (hit A)) :
    r*(∑ i∈A,x i*weights i)<expect q f := by
  classical
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image A weights hA
  let b := weights j
  have b0 : 0<b := good j hj
  let g (S : Bundle I) := f S-b*hit A S
  have gn : ∀ S,0≤g S := by
    intro S
    unfold g hit
    split
    next h =>
      obtain ⟨i,hi,hs⟩ := h
      have hB := hm i hi
      have hD := dominates S i hi hs
      dsimp [b] at *
      linarith only [hB,hD]
    next => simpa using nonneg S
  have hh := weighted_hit_lower hq hitbound A (fun i => weights i-b) g
    (fun i hi => sub_nonneg.mpr (hm i hi)) gn (fun S i hi hs => by
      unfold g
      rw [hit_eq_one_of hi hs,mul_one]
      exact sub_le_sub_right (dominates S i hi hs) _)
  have Eg : expect q g=expect q f-b*expect q (hit A) :=
    expect_objective_sub_hit _ _ _ _
  have hs : (∑ i∈A,x i*(weights i-b))=(∑ i∈A,x i*weights i)-b*(∑ i∈A,x i) := by
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Eg,hs] at hh
  have ht := mul_lt_mul_of_pos_left strict b0
  nlinarith only [hh,ht]

theorem expect_obj_add_layer (q : Law I) (f g : Bundle I → ℝ) :
    expect q (fun S => f S+g S) = expect q f+expect q g := by
  unfold expect
  simp only [mul_add,Finset.sum_add_distrib]

/-- If two positive-probability singletons have unequal values, the universal
low-mass witness strictly exceeds the sharp coefficient times the modular
upper envelope for this objective. -/
theorem unequal_singleton_strict_envelope (x : I → ℝ) (k : I) {t : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ l,0≤x l ∧ x l≤t)
    (s0 : 0<total x) (s1 : total x≤1)
    {f : Bundle I → ℝ} (hf : Admissible f) {i j : I}
    (xi : 0<x i) (xj : 0<x j) (lt : f (single i)<f (single j)) :
    retained (total x) t*(∑ l,x l*f (single l))<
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
  have proper : (∑ l∈A,x l)<total x := by
    have incl : A⊆Finset.univ.erase i := by
      intro l hl
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      intro e
      subst l
      exact (lt_irrefl b) (Finset.mem_filter.mp hl).2
    have qA := Finset.sum_le_sum_of_subset_of_nonneg incl (fun l _ _ => (hx l).1)
    have qI := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
    unfold total
    linarith only [qA,qI,xi]
  have strict := maxDiluted_hit_strict x k ht hk hx s0 A proper ⟨j,jm,xj⟩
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
  have U := weighted_hit_lower_strict hq.toHasMarginals.nonneg hb A ⟨j,jm⟩
    (fun l => f (single l)-b) hi
    (fun l hl => sub_pos.mpr (Finset.mem_filter.mp hl).2)
    (fun _ => le_max_right _ _)
    (fun S l _ h => (sub_le_sub_right (mono S l h) b).trans (le_max_left _ _)) strict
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
  change r*(∑ l,x l*f (single l))<expect q f
  rw [hw,mul_add,H]
  exact add_lt_add_of_le_of_lt L U

#print axioms weighted_hit_lower_strict
#print axioms unequal_singleton_strict_envelope
end
end MathProofs.CorrelationGapFinite
