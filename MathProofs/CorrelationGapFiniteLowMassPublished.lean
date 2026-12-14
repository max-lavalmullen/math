import MathProofs.CorrelationGapFiniteLowMassSharp

namespace MathProofs.CorrelationGapFinite
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem maximal_coordinate {x : I → ℝ} (h : 0<total x) :
    ∃ k : I, 0<x k ∧ ∀ i,x i≤x k := by
  classical
  have hn : (Finset.univ : Finset I).Nonempty := by
    by_contra! z
    have he : (Finset.univ : Finset I)=∅ := Finset.not_nonempty_iff_eq_empty.mp z
    simp [total,he] at h
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ x hn
  refine ⟨k,?_,fun i => hk i (Finset.mem_univ i)⟩
  by_contra! hkn
  have hz : total x ≤ 0 := Finset.sum_nonpos fun i _ => (hk i (Finset.mem_univ i)).trans hkn
  linarith only [h,hz]

theorem retained_ge_fixed_mass {s t : ℝ} (h : 0<s) :
    1-s/4≤retained s t := by
  have e : retained s t-(1-s/4) = (t-s/2)^2/s := by
    unfold retained
    field_simp [h.ne']
    <;> ring
  rw [← sub_nonneg, e]
  exact div_nonneg (sq_nonneg _) h.le

def FixedMassGuarantee (I : Type*) [Fintype I] [DecidableEq I] (s r : ℝ) : Prop :=
  ∀ (x : I → ℝ) (f : Bundle I → ℝ) (p : Law I),
    (∀ i,0≤x i) → total x=s → Admissible f → HasMarginals p x →
    ∃ q, IsPI q x ∧ r*expect p f≤expect q f

/-- Exact worst case with a prescribed positive total at most one, in every
ground set containing two distinct elements. -/
theorem fixed_mass_retention_iff (a b : I) (hab : a≠b) {s r : ℝ}
    (h0 : 0<s) (h1 : s≤1) :
    FixedMassGuarantee I s r ↔ r≤1-s/4 := by
  constructor
  · intro H
    let x (i : I) : ℝ := (if i=a then s/2 else 0)+(if i=b then s/2 else 0)
    have ha : x a=s/2 := by simp [x,hab]
    have sh0 : 0≤s/2 := by positivity
    have xb (i : I) : 0≤x i ∧ x i≤s/2 := by
      by_cases hA:i=a
      · subst i; simp [ha,sh0]
      · by_cases hB:i=b <;> simp [x,hA,hB,hab,hab.symm,sh0]
    have hs : total x=s := by
      simp only [total,x,Finset.sum_add_distrib]
      simp
    have k0 : 0<s/2 := by linarith only [h0]
    have step := (fixed_marginal_retention_iff x a k0 ha xb
      (hs.symm ▸ h0) (hs.symm ▸ h1)).mp
      (fun f p hf hp => H x f p (fun i => (xb i).1) hs hf hp)
    rw [hs] at step
    have e : retained s (s/2)=1-s/4 := by
      unfold retained
      field_simp [h0.ne']
      <;> ring
    simpa only [e] using step
  · intro H x f p hx hs hf hp
    have hxs : 0<total x := hs.symm ▸ h0
    obtain ⟨k,hk,hmax⟩ := maximal_coordinate hxs
    -- Rewrite the coefficient at the actual vector's total.
    have hr : r≤retained (total x) (x k) := by
      rw [hs]
      exact H.trans (retained_ge_fixed_mass h0)
    refine (fixed_marginal_retention_iff x k hk rfl
      (fun i => ⟨hx i,hmax i⟩) hxs (hs.symm ▸ h1)).mpr hr f p hf hp

theorem orAll_maxDiluted_value (x : I → ℝ) (k : I) {t : ℝ} (ht : 0<t) (hk : x k=t) :
    expect (maxDilutedLaw x t) orAll = total x-t*(total x-t) := by
  unfold orAll
  rw [maxDiluted_hit]
  have p0 : (∏ i: I,(1-x i/t))=0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk,div_self ht.ne',sub_self])
  rw [p0,sub_zero,mul_one]
  change t^2+(1-t)*total x=_
  ring

/-- At each fixed low-total vector the OR objective attains both exact
maxima. The same independent witness works for all other objectives. -/
theorem orAll_two_exact_values (x : I → ℝ) (k : I) {t : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ i,0≤x i ∧ x i≤t)
    (s0 : 0<total x) (s1 : total x≤1) :
    (∃ p,HasMarginals p x ∧ expect p orAll=total x) ∧
    (∀ p,HasMarginals p x → expect p orAll≤total x) ∧
    (∃ q,IsPI q x ∧ expect q orAll=total x-t*(total x-t)) ∧
    (∀ q,IsPI q x → expect q orAll≤total x-t*(total x-t)) := by
  have ⟨hq,_⟩ := fixed_marginal_uniform_witness x k ht hk hx s0 s1
  refine ⟨⟨singletonCompletion x,singletonCompletion_marginals x (fun i => (hx i).1) s1,
    singletonCompletion_or x⟩,?_,⟨maxDilutedLaw x t,hq,orAll_maxDiluted_value x k ht hk⟩,?_⟩
  · intro p hp
    have g := normalized_expect_upper orAll_admissible orAll_empty hp
    simpa only [orAll_single,mul_one,total] using g
  · intro q h
    simpa only [hk] using orAll_upper_pi k h

#print axioms fixed_marginal_uniform_witness
#print axioms fixed_marginal_retention_iff
#print axioms orAll_two_exact_values
#print axioms fixed_mass_retention_iff
end
end MathProofs.CorrelationGapFinite
