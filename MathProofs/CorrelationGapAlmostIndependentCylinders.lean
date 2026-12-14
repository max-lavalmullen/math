import MathProofs.CorrelationGapAlmostIndependentLaws

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (expect productLaw weight HasMarginals productLaw_factored)
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem IsAlmostIndependent.expect_proper_observable {x : I → ℝ} {p : Law I}
    (hp : IsAlmostIndependent x p) (A : Finset I) (hA : A ≠ Finset.univ)
    (g : Bundle I → ℝ)
    (hg : ∀ S T, (∀ i ∈ A, S i = T i) → g S = g T) :
    expect p g = expect (productLaw x) g := by
  classical
  obtain ⟨delta,rfl⟩ := hp.eq_shift
  obtain ⟨j,hj⟩ : ∃ j : I, j ∉ A := by
    by_contra H
    push_neg at H
    exact hA (Finset.eq_univ_of_forall H)
  have z := parity_annihilates_proper_support A j hj g hg
  unfold expect ParityShift
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, z, mul_zero, add_zero]

def cylinder (A : Finset I) (b S : Bundle I) : ℝ :=
  if ∀ i∈A, S i=b i then 1 else 0

theorem cylinder_factor (x : I → ℝ) (A : Finset I) (b : Bundle I) :
    expect (productLaw x) (cylinder A b) = ∏ i∈A, weight x i (b i) := by
  classical
  have point (S : Bundle I) : cylinder A b S =
      ∏ i, (if i∈A then if S i=b i then (1:ℝ) else 0 else 1) := by
    unfold cylinder
    split
    · symm
      exact Finset.prod_eq_one (fun i _ => by by_cases hi : i∈A <;> simp [hi,‹∀ i∈A,S i=b i› i])
    · rename_i hh
      push_neg at hh
      obtain ⟨i,hi,hne⟩ := hh
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,hne])
  rw [show cylinder A b = (fun S => ∏ i, if i∈A then if S i=b i then 1 else 0 else 1)
    from funext point, productLaw_factored x (fun i a => if i∈A then if a=b i then 1 else 0 else 1)]
  calc
    _ = ∏ i, (if i∈A then weight x i (b i) else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i∈A
      · cases h : b i <;> simp [Fintype.sum_bool, hi, h, weight]
      · simp [Fintype.sum_bool, hi, weight]
    _ = _ := by rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

/-- The proper-moment formulation used in the audit is equivalent to
the full factorization of the probability of every proper cylinder
pattern, not just all-ones patterns. -/
theorem almostIndependent_iff_proper_cylinders (x : I → ℝ) (p : Law I) :
    IsAlmostIndependent x p ↔
      HasMarginals p x ∧ ∀ A : Finset I, A≠Finset.univ → ∀ b : Bundle I,
        expect p (cylinder A b) = ∏ i∈A, weight x i (b i) := by
  constructor
  · intro hp
    refine ⟨hp.1, fun A hA b => ?_⟩
    rw [hp.expect_proper_observable A hA, cylinder_factor]
    intro S T h
    have eq :
        (∀ i∈A, S i=b i) ↔ (∀ i∈A, T i=b i) := by
      exact ⟨fun hs i hi => (h i hi).symm.trans (hs i hi),
        fun ht i hi => (h i hi).trans (ht i hi)⟩
    simp only [cylinder,eq]
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun A hA => ?_⟩
    have E : moment p A = expect p (cylinder A allOn) := by
      unfold moment expect cylinder
      apply Finset.sum_congr rfl
      intro S _
      have e : A⊆active S ↔ ∀ i∈A,S i=allOn i :=
        ⟨fun f i hi=>mem_active.mp (f hi),fun f i hi=>mem_active.mpr (f i hi)⟩
      by_cases hh : A⊆active S
      · rw [if_pos hh,if_pos (e.mp hh),mul_one]
      · rw [if_neg hh,if_neg (fun f=> hh (e.mpr f)),mul_zero]
    rw [E,h A hA]
    simp [allOn,weight]

end

#print axioms IsAlmostIndependent.expect_proper_observable
#print axioms almostIndependent_iff_proper_cylinders

end MathProofs.CorrelationGapAlmostIndependent
