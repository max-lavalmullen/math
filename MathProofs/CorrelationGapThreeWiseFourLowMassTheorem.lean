import MathProofs.CorrelationGapAlmostIndependentCompare
import MathProofs.CorrelationGapThreeWiseFourLowMassEndpoint
import MathProofs.CorrelationGapThreeWiseFourLowMassAlgebra
import Mathlib.Tactic.FinCases

namespace MathProofs.CorrelationGapThreeWiseFour
open scoped BigOperators
open MathProofs.CorrelationGapAlmostIndependent
open MathProofs.CorrelationGapFinite (productLaw hit expect total Admissible HasMarginals
  productLaw_hit singletonCompletion singletonCompletion_marginals)
noncomputable section

private theorem one_zero_triple_bound (y : Fin 4 → ℝ) (hy : ∀ i, y i≤1)
    (j : Fin 4) (hj : y j=0) :
    (∑ i,y i) * threeIndependentRetention (∑ i,y i) ≤ 1-(∏ i,(1-y i)) := by
  simp only [Fin.sum_univ_four, Fin.prod_univ_four]
  fin_cases j
  · change y 0=0 at hj
    rw [hj]
    simp only [zero_add, sub_zero, one_mul]
    exact proper_triple_hit_bound _ _ _ (hy 1) (hy 2) (hy 3)
  · change y 1=0 at hj
    rw [hj]
    simp only [add_zero, sub_zero, mul_one]
    exact proper_triple_hit_bound _ _ _ (hy 0) (hy 2) (hy 3)
  · change y 2=0 at hj
    rw [hj]
    simp only [add_zero, sub_zero, mul_one]
    exact proper_triple_hit_bound _ _ _ (hy 0) (hy 1) (hy 3)
  · change y 3=0 at hj
    rw [hj]
    simp only [add_zero, sub_zero, mul_one]
    exact proper_triple_hit_bound _ _ _ (hy 0) (hy 1) (hy 2)

theorem proper_hit_lower (x : Fin 4 → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1)
    (hs : total x≤1) (A : Finset (Fin 4)) (ha : A ≠ Finset.univ) :
    fourRetention (total x)*(∑ i∈A,x i) ≤ expect (productLaw x) (hit A) := by
  classical
  obtain ⟨j,hj⟩ : ∃ j : Fin 4, j ∉ A := by
    by_contra H
    push_neg at H
    exact ha (Finset.eq_univ_of_forall H)
  let y : Fin 4 → ℝ := fun i => if i∈A then x i else 0
  have hy (i : Fin 4) : y i≤1 := by by_cases h : i ∈ A <;> simp [y,h,(hx i).2]
  have sumy : (∑ i,y i) = ∑ i∈A,x i := by
    simp only [y, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have prodY : (∏ i, (1-y i)) = ∏ i∈A,(1-x i) := by
    have e (i : Fin 4) : 1-y i = if i∈A then 1-x i else 1 := by
      by_cases h : i ∈ A <;> simp [y,h]
    simp only [e, ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h3 := one_zero_triple_bound y hy j (by simp [y,hj])
  rw [sumy,prodY] at h3
  rw [productLaw_hit]
  set z := ∑ i∈A,x i
  have z0 : 0≤z := Finset.sum_nonneg (fun i _ => (hx i).1)
  have zle : z≤total x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
    (fun i _ _ => (hx i).1)
  have s0 : 0≤total x := z0.trans zle
  have C : fourRetention (total x)≤threeIndependentRetention z := by
    by_cases h : total x = 0
    · have zz : z=0 := le_antisymm (h ▸ zle) z0
      simp [h,zz,threeIndependentRetention,fourRetention]
    · exact ((independent_triple_beats_full (total x) (lt_of_le_of_ne s0 (Ne.symm h)) hs).le).trans
        (triple_retention_antitone zle hs)
  calc
    _ ≤ threeIndependentRetention z*z := mul_le_mul_of_nonneg_right C z0
    _ = z*threeIndependentRetention z := mul_comm _ _
    _ ≤ _ := h3

theorem four_simultaneous_bound (x : Fin 4 → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1)
    (hs : total x≤1) :
    ∃ q, IsAlmostIndependent x q ∧
      ∀ A : Finset (Fin 4), fourRetention (total x)*(∑ i∈A,x i) ≤ expect q (hit A) := by
  obtain ⟨q,hq,hfull,_⟩ := full_at_allOn_shift x hx hs
  refine ⟨q,hq,?_⟩
  intro A
  by_cases hA : A = Finset.univ
  · subst A
    rw [hfull]
    have F := cubic_bonferroni_minimum (x 0) (x 1) (x 2) (x 3) (hx 0).1 (hx 1).1
      (hx 2).1 (hx 3).1 (by simpa [total,Fin.sum_univ_four] using hs)
    simpa [total,Fin.sum_univ_four,mul_comm] using F
  · obtain ⟨delta,hq'⟩ := hq.eq_shift
    rw [hq',expect_hit_proper_shift x delta hA]
    exact proper_hit_lower x hx hs A hA

/-- Exact worst retained fraction, optimized over all marginal vectors
of a prescribed positive total up to one and all monotone submodular
objectives, for four three-wise independent Bernoulli coordinates. -/
theorem sharp_four_fixed_mass (s r : ℝ) (s0 : 0<s) (s1 : s≤1) :
    (∀ (x : Fin 4 → ℝ), (∀ i, 0≤x i ∧ x i≤1) → total x=s →
      ∀ (f : Bundle (Fin 4) → ℝ) (p : Law (Fin 4)),
        Admissible f → HasMarginals p x →
        ∃ q, IsAlmostIndependent x q ∧ r*expect p f≤expect q f) ↔
      r≤fourRetention s := by
  constructor
  · intro H
    let x : Fin 4 → ℝ := fun _ => s/4
    have hx (i : Fin 4) : 0≤x i ∧ x i≤1 := by dsimp [x]; constructor <;> linarith only [s0,s1]
    have he : total x=s := by simp [total,x,Fin.sum_univ_four] <;> ring
    let p := singletonCompletion x
    have hp : HasMarginals p x :=
      singletonCompletion_marginals x (fun i => (hx i).1) (he ▸ s1)
    obtain ⟨q,hq,bc⟩ := H x hx he (hit Finset.univ) p (hit_admissible _) hp
    rw [show expect p (hit Finset.univ) = s by
      rw [show p = singletonCompletion x from rfl, expect_singletonCompletion_hit]
      exact he] at bc
    obtain ⟨Q,hQ,hfull,hmax⟩ := full_at_allOn_shift x hx (he ▸ s1)
    have htop : expect Q (hit Finset.univ) = s*fourRetention s := by
      rw [hfull, ← uniform_full_hit]
      dsimp [x]
      ring
    have bd := bc.trans (hmax q hq Finset.univ)
    rw [htop,mul_comm s] at bd
    exact le_of_mul_le_mul_right bd s0
  · intro hr x hx hs f p hf hp
    have hs1 : total x≤1 := hs ▸ s1
    have hs0 : 0<total x := hs ▸ s0
    obtain ⟨q,hq,hmax,sharp⟩ :=
      characterize_sharp_retention x hx (show 1<Fintype.card (Fin 4) by simp) hs0 hs1
    obtain ⟨Q,hQ,hitQ⟩ := four_simultaneous_bound x hx hs1
    apply (sharp r).mpr _ f p hf hp
    intro A
    have sum0 : 0≤∑ i∈A,x i := Finset.sum_nonneg (fun i _ => (hx i).1)
    have hd := (mul_le_mul_of_nonneg_right hr sum0).trans (by simpa only [hs] using hitQ A)
    exact hd.trans (hmax Q hQ A)

/-- On the entire low-mass region the worst retained fraction is 11/16,
so the reciprocal correlation gap is exactly 16/11. -/
theorem sharp_four_low_mass (r : ℝ) :
    (∀ (x : Fin 4 → ℝ), (∀ i,0≤x i ∧ x i≤1) → 0<total x → total x≤1 →
      ∀ (f : Bundle (Fin 4) → ℝ) (p : Law (Fin 4)),
        Admissible f → HasMarginals p x →
        ∃ q, IsAlmostIndependent x q ∧ r*expect p f≤expect q f) ↔
      r≤11/16 := by
  constructor
  · intro H
    have he := (sharp_four_fixed_mass 1 r (by norm_num) le_rfl).mp
      (fun x hx hs => H x hx (hs ▸ (by norm_num)) (hs ▸ le_rfl))
    norm_num [fourRetention] at he
    exact he
  · intro H x hx hs0 hs1
    have hh := H.trans (eleven_sixteenths_le_fourRetention (total x) hs1)
    exact (sharp_four_fixed_mass (total x) r hs0 hs1).mpr hh x hx rfl

end

#print axioms proper_hit_lower
#print axioms four_simultaneous_bound
#print axioms sharp_four_fixed_mass
#print axioms sharp_four_low_mass

end MathProofs.CorrelationGapThreeWiseFour
