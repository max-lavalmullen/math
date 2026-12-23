import MathProofs.CorrelationGapAlmostIndependentParity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
section
variable {I : Type*} [Fintype I] [DecidableEq I]

def active (S : Bundle I) : Finset I := Finset.univ.filter (fun i => S i = true)

theorem mem_active {S : Bundle I} {i : I} : i ∈ active S ↔ S i = true := by
  simp [active]

theorem active_injective : Function.Injective (active (I := I)) := by
  intro S T h
  funext i
  have eq : S i = true ↔ T i = true := by
    simpa only [mem_active] using (show i ∈ active S ↔ i ∈ active T from h ▸ Iff.rfl)
  cases hs : S i <;> cases ht : T i <;> simp_all

def moment (p : Law I) (A : Finset I) : ℝ :=
  ∑ S : Bundle I, if A ⊆ active S then p S else 0

theorem moment_sub (p q : Law I) (A : Finset I) :
    moment (fun S => p S - q S) A = moment p A - moment q A := by
  unfold moment
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  split <;> simp_all

/-- Full upper-set moments determine even a signed mass exactly. -/
theorem zero_of_all_moments_zero (p : Law I) (hp : ∀ A, moment p A = 0) :
    ∀ S, p S = 0 := by
  classical
  intro S
  by_contra hS
  let E : Finset (Bundle I) := Finset.univ.filter (fun T => p T ≠ 0)
  have hn : E.Nonempty := ⟨S, by simp [E, hS]⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image E (fun U => (active U).card) hn
  have hTp : p T ≠ 0 := (Finset.mem_filter.mp hT).2
  have eq : moment p (active T) = p T := by
    unfold moment
    rw [Finset.sum_eq_single T]
    · simp
    · intro U _ hUT
      by_cases h : active T ⊆ active U
      · rw [if_pos h]
        by_contra hUp
        have hU : U ∈ E := by simp [E, hUp]
        have hn' : active T ≠ active U := fun e => hUT (active_injective e).symm
        have hh : active T ⊂ active U := Finset.ssubset_iff_subset_ne.mpr ⟨h, hn'⟩
        exact (not_lt_of_ge (hmax U hU)) (Finset.card_lt_card hh)
      · simp [h]
    · simp
  exact hTp (eq.symm.trans (hp (active T)))

def allOn : Bundle I := fun _ => true

theorem moment_univ (p : Law I) : moment p Finset.univ = p allOn := by
  classical
  unfold moment
  rw [Finset.sum_eq_single allOn]
  · simp [active, allOn]
  · intro T _ hT
    apply if_neg
    intro h
    apply hT
    funext i
    exact mem_active.mp (h (Finset.mem_univ i))
  · simp

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

theorem parity_sq (S : Bundle I) : parity S ^ 2 = 1 := by
  unfold parity
  rw [pow_two, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  simpa [pow_two] using sign_sq (S i)

theorem moment_parity_of_proper (A : Finset I) (hA : A ≠ Finset.univ) :
    moment (fun S : Bundle I => parity S) A = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : I, j ∉ A := by
    by_contra h
    push_neg at h
    exact hA (Finset.eq_univ_of_forall h)
  let f : Bundle I → ℝ := fun S => if A ⊆ active S then 1 else 0
  have eq : moment (fun S : Bundle I => parity S) A =
      ∑ S : Bundle I, parity S * f S := by
    unfold moment
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : A ⊆ active S <;> simp [f, h]
  rw [eq]
  apply parity_annihilates_proper_support A j hj f
  intro S T h
  have eq' : (A ⊆ active S) ↔ (A ⊆ active T) := by
    constructor
    · intro hs i hi
      rw [mem_active, ← h i hi]
      exact mem_active.mp (hs hi)
    · intro ht i hi
      rw [mem_active, h i hi]
      exact mem_active.mp (ht hi)
  simp only [f, eq']

/-- The signed difference of any two laws with the same proper joint
moments is uniquely a scalar multiple of the parity character. -/
theorem same_proper_moments_iff (p q : Law I) :
    (∀ A : Finset I, A ≠ Finset.univ → moment p A = moment q A) ↔
      ∃ delta : ℝ, ∀ S, p S - q S = delta * parity S := by
  constructor
  · intro h
    let delta := (p allOn - q allOn) * parity (allOn (I := I))
    let z : Law I := fun S => (p S - q S) - delta * parity S
    have hz (A : Finset I) : moment z A = 0 := by
      by_cases hA : A = Finset.univ
      · subst A
        rw [moment_univ]
        dsimp [z, delta]
        rw [mul_assoc, ← pow_two, parity_sq, mul_one, sub_self]
      · change moment (fun S => (p S - q S) - delta * parity S) A = 0
        rw [moment_sub, moment_sub, h A hA, sub_self]
        have he : moment (fun S => delta * parity S) A =
            delta * moment (fun S => parity S) A := by
          unfold moment
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S _
          by_cases h : A ⊆ active S <;> simp [h]
        rw [he, moment_parity_of_proper A hA, mul_zero, sub_self]
    exact ⟨delta, fun S => sub_eq_zero.mp (zero_of_all_moments_zero z hz S)⟩
  · rintro ⟨delta, he⟩ A hA
    have eq : moment (fun S => p S - q S) A =
        delta * moment (fun S => parity S) A := by
      unfold moment
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : A ⊆ active S <;> simp [h, he]
    rw [moment_sub, moment_parity_of_proper A hA, mul_zero] at eq
    exact sub_eq_zero.mp eq

end

#print axioms zero_of_all_moments_zero
#print axioms same_proper_moments_iff

end MathProofs.CorrelationGapAlmostIndependent
