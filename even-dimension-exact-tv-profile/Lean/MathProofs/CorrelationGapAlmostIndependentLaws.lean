import MathProofs.CorrelationGapAlmostIndependentMoment
import MathProofs.CorrelationGapFiniteLowMassProduct

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def noneOn : Bundle I := fun _ => false

theorem parity_noneOn : parity (noneOn (I := I)) = 1 := by
  simp [parity, sign, noneOn]

theorem moment_productLaw (x : I → ℝ) (A : Finset I) :
    moment (MathProofs.CorrelationGapFinite.productLaw x) A = ∏ i ∈ A, x i := by
  have h : moment (MathProofs.CorrelationGapFinite.productLaw x) A = MathProofs.CorrelationGapFinite.expect (MathProofs.CorrelationGapFinite.productLaw x) (MathProofs.CorrelationGapFinite.exactPattern A true) := by
    unfold moment MathProofs.CorrelationGapFinite.expect MathProofs.CorrelationGapFinite.exactPattern
    apply Finset.sum_congr rfl
    intro S _
    have E : (A ⊆ active S) ↔ (∀ i ∈ A, S i = true) := by
      exact ⟨fun h i hi => mem_active.mp (h hi), fun h i hi => mem_active.mpr (h i hi)⟩
    by_cases h : A ⊆ active S
    · rw [if_pos h, if_pos (E.mp h), mul_one]
    · rw [if_neg h, if_neg (fun f => h (E.mpr f)), mul_zero]
  rw [h, MathProofs.CorrelationGapFinite.productLaw_pattern]
  simp [MathProofs.CorrelationGapFinite.weight]

theorem moment_empty (p : Law I) : moment p ∅ = ∑ S, p S := by
  simp [moment]

theorem moment_singleton (p : Law I) (i : I) :
    moment p {i} = MathProofs.CorrelationGapFinite.marginal p i := by
  unfold moment MathProofs.CorrelationGapFinite.marginal MathProofs.CorrelationGapFinite.expect MathProofs.CorrelationGapFinite.bit
  apply Finset.sum_congr rfl
  intro S _
  cases h : S i <;> simp [mem_active, h]

def ParityShift (x : I → ℝ) (delta : ℝ) : Law I :=
  fun S => MathProofs.CorrelationGapFinite.productLaw x S + delta * parity S

theorem shift_proper_moments (x : I → ℝ) (delta : ℝ) (A : Finset I)
    (hA : A ≠ Finset.univ) :
    moment (ParityShift x delta) A = ∏ i ∈ A, x i := by
  rw [← moment_productLaw]
  apply (same_proper_moments_iff (ParityShift x delta) (MathProofs.CorrelationGapFinite.productLaw x)).mpr _ A hA
  exact ⟨delta, fun S => by unfold ParityShift; ring⟩

/-- Probability laws with the indicated marginals and mutual independence
on every proper collection of coordinates. -/
def IsAlmostIndependent (x : I → ℝ) (p : Law I) : Prop :=
  MathProofs.CorrelationGapFinite.HasMarginals p x ∧ ∀ A : Finset I, A ≠ Finset.univ → moment p A = ∏ i ∈ A, x i

theorem IsAlmostIndependent.eq_shift {x : I → ℝ} {p : Law I}
    (h : IsAlmostIndependent x p) :
    ∃ delta : ℝ, p = ParityShift x delta := by
  obtain ⟨delta,hdelta⟩ :=
    (same_proper_moments_iff p (MathProofs.CorrelationGapFinite.productLaw x)).mp (fun A hA => by
      rw [h.2 A hA, moment_productLaw])
  refine ⟨delta, funext fun S => ?_⟩
  unfold ParityShift
  linarith only [hdelta S]

theorem shift_isAlmostIndependent (x : I → ℝ) (delta : ℝ)
    (hcard : 1 < Fintype.card I) (hn : ∀ S, 0 ≤ ParityShift x delta S) :
    IsAlmostIndependent x (ParityShift x delta) := by
  refine ⟨⟨hn, ?_, ?_⟩, fun A hA => shift_proper_moments x delta A hA⟩
  · rw [← moment_empty, shift_proper_moments]
    · simp
    · intro he
      have h := congrArg Finset.card he
      simp at h
      omega
  · intro i
    rw [← moment_singleton, shift_proper_moments]
    · simp
    · intro he
      have h := congrArg Finset.card he
      simp at h
      omega

theorem expect_hit_proper_shift (x : I → ℝ) (delta : ℝ)
    {A : Finset I} (hA : A ≠ Finset.univ) :
    MathProofs.CorrelationGapFinite.expect (ParityShift x delta) (MathProofs.CorrelationGapFinite.hit A) = MathProofs.CorrelationGapFinite.expect (MathProofs.CorrelationGapFinite.productLaw x) (MathProofs.CorrelationGapFinite.hit A) := by
  classical
  obtain ⟨j,hj⟩ : ∃ j : I, j ∉ A := by
    by_contra h
    push_neg at h
    exact hA (Finset.eq_univ_of_forall h)
  have vanish : ∑ S : Bundle I, parity S * MathProofs.CorrelationGapFinite.hit A S = 0 := by
    apply parity_annihilates_proper_support A j hj
    intro S T h
    have E : (∃ i ∈ A, S i = true) ↔ (∃ i ∈ A, T i = true) := by
      constructor
      · rintro ⟨i,hi,hs⟩
        exact ⟨i,hi,h i hi ▸ hs⟩
      · rintro ⟨i,hi,ht⟩
        exact ⟨i,hi,(h i hi).symm ▸ ht⟩
    simp [MathProofs.CorrelationGapFinite.hit, E]
  unfold ParityShift MathProofs.CorrelationGapFinite.expect
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, vanish, mul_zero, add_zero]

theorem expect_full_hit (p : Law I) (mass : ∑ S, p S = 1) :
    MathProofs.CorrelationGapFinite.expect p (MathProofs.CorrelationGapFinite.hit Finset.univ) = 1 - p noneOn := by
  classical
  have h' (S : Bundle I) : MathProofs.CorrelationGapFinite.hit Finset.univ S = 1 - MathProofs.CorrelationGapFinite.dirac noneOn S := by
    by_cases h : S = noneOn
    · simp [h, MathProofs.CorrelationGapFinite.hit, MathProofs.CorrelationGapFinite.dirac, noneOn]
    · have hex : ∃ i, S i = true := by
        by_contra hno
        push_neg at hno
        apply h
        funext i
        cases H : S i
        · rfl
        · exact (hno i H).elim
      simp [MathProofs.CorrelationGapFinite.hit, MathProofs.CorrelationGapFinite.dirac, h, hex]
  unfold MathProofs.CorrelationGapFinite.expect
  simp_rw [h', mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, mass]
  congr 1
  simp [MathProofs.CorrelationGapFinite.dirac, mul_ite]

theorem parity_eq_one_or_neg_one (S : Bundle I) :
    parity S = 1 ∨ parity S = -1 := by
  have h : (parity S - 1) * (parity S + 1) = 0 := by
    nlinarith only [parity_sq S]
  rcases mul_eq_zero.mp h with h | h
  · left; linarith only [h]
  · right; linarith only [h]

/-- The even endpoint of the probability-law interval simultaneously
maximizes every subset hit, including the full-set hit. -/
theorem attaining_shift (x : I → ℝ) (hx : ∀ i, 0≤x i ∧ x i≤1)
    (hcard : 1 < Fintype.card I) :
    ∃ (T : Bundle I) (q : Law I),
      parity T = 1 ∧
      (∀ S, parity S = 1 → MathProofs.CorrelationGapFinite.productLaw x T ≤ MathProofs.CorrelationGapFinite.productLaw x S) ∧
      q = ParityShift x (-MathProofs.CorrelationGapFinite.productLaw x T) ∧
      IsAlmostIndependent x q ∧
      (∀ (p : Law I), IsAlmostIndependent x p → ∀ A,
        MathProofs.CorrelationGapFinite.expect p (MathProofs.CorrelationGapFinite.hit A) ≤ MathProofs.CorrelationGapFinite.expect q (MathProofs.CorrelationGapFinite.hit A)) := by
  classical
  let E : Finset (Bundle I) := Finset.univ.filter (fun S => parity S = 1)
  have hE : E.Nonempty := ⟨noneOn, by simp [E, parity_noneOn]⟩
  obtain ⟨T,hT,hmin⟩ := Finset.exists_min_image E (MathProofs.CorrelationGapFinite.productLaw x) hE
  have parT : parity T = 1 := (Finset.mem_filter.mp hT).2
  have minT (S : Bundle I) (h : parity S = 1) :
      MathProofs.CorrelationGapFinite.productLaw x T ≤ MathProofs.CorrelationGapFinite.productLaw x S := hmin S (by simp [E,h])
  let q := ParityShift x (-MathProofs.CorrelationGapFinite.productLaw x T)
  have hqn (S : Bundle I) : 0 ≤ q S := by
    change 0 ≤ MathProofs.CorrelationGapFinite.productLaw x S + (-MathProofs.CorrelationGapFinite.productLaw x T) * parity S
    rcases parity_eq_one_or_neg_one S with h | h
    · rw [h,mul_one]; linarith only [minT S h]
    · rw [h,mul_neg_one,neg_neg]
      exact add_nonneg (MathProofs.CorrelationGapFinite.productLaw_nonneg x hx S) (MathProofs.CorrelationGapFinite.productLaw_nonneg x hx T)
  have hq := shift_isAlmostIndependent x _ hcard hqn
  refine ⟨T,q,parT,minT,rfl,hq,?_⟩
  intro p hp A
  obtain ⟨delta, hp'⟩ := hp.eq_shift
  by_cases hA : A = Finset.univ
  · subst A
    rw [expect_full_hit p hp.1.mass, expect_full_hit q hq.1.mass]
    have h := hp.1.nonneg T
    rw [hp'] at h ⊢
    change 0 ≤ MathProofs.CorrelationGapFinite.productLaw x T + delta * parity T at h
    rw [parT,mul_one] at h
    change 1 - (MathProofs.CorrelationGapFinite.productLaw x noneOn + delta * parity noneOn) ≤
      1 - (MathProofs.CorrelationGapFinite.productLaw x noneOn + (-MathProofs.CorrelationGapFinite.productLaw x T) * parity noneOn)
    rw [parity_noneOn,mul_one,mul_one]
    linarith only [h]
  · rw [hp', expect_hit_proper_shift x delta hA, expect_hit_proper_shift x _ hA]

end

#print axioms shift_isAlmostIndependent
#print axioms expect_hit_proper_shift
#print axioms attaining_shift

end MathProofs.CorrelationGapAlmostIndependent
