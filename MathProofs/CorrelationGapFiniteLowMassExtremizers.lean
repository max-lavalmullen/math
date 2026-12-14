import MathProofs.CorrelationGapFiniteLowMassPublished
import MathProofs.CorrelationGapFiniteLowMassEquality

namespace MathProofs.CorrelationGapFinite
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem atom_zero_outside_active {x : I → ℝ} {p : Law I}
    (hp : HasMarginals p x) (hx : ∀ i,0≤x i) (S : Bundle I)
    (outside : ¬ included S (bits (active x))) : p S=0 := by
  classical
  unfold included at outside
  push_neg at outside
  obtain ⟨i,hi,hnot⟩ := outside
  have inact : i∉active x := by
    intro H
    apply hnot
    simp [bits,H]
  have xpos : ¬0<x i := by simpa [active] using inact
  have xzero : x i=0 := le_antisymm (not_lt.mp xpos) (hx i)
  have bound := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun T : Bundle I => p T*bit (T i))
    (fun T _ => mul_nonneg (hp.nonneg T) (by cases h:T i <;> simp [bit]))
    (Finset.mem_univ S)
  have bound' : p S≤marginal p i := by
    simpa only [bit,hi,ite_true,mul_one,marginal,expect] using bound
  rw [hp.first,xzero] at bound'
  exact le_antisymm bound' (hp.nonneg S)

theorem expected_or_scale_on_active {x : I → ℝ} {p : Law I} (hp : HasMarginals p x)
    (hx : ∀ i,0≤x i) {f : Bundle I → ℝ} {c : ℝ}
    (zero : f empty=0)
    (const : ∀ S,included S (bits (active x)) → (∃ i,S i=true) → f S=c) :
    expect p f=c*expect p orAll := by
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  by_cases inA : included S (bits (active x))
  · by_cases ne : ∃ i,S i=true
    · obtain ⟨i,hi⟩ := ne
      have hv : orAll S=1 := hit_eq_one_of (Finset.mem_univ i) hi
      rw [const S inA ⟨i,hi⟩,hv,mul_one,mul_comm]
    · simp [orAll_eq_zero ne,zero,orAll_empty]
  · simp [atom_zero_outside_active hp hx S inA]

def ExactValue (ok : Law I → Prop) (f : Bundle I → ℝ) (v : ℝ) : Prop :=
  (∃ p,ok p ∧ expect p f=v) ∧ ∀ p,ok p → expect p f≤v

/-- All objectives saturating the low-mass inequality are rank-one coverage,
up to scale and changes on sets that have probability zero under every
law with the specified marginals.  Zero objectives count as equality
of welfare, not as positive-ratio extremizers. -/
theorem fixed_marginal_extremizers_iff (x : I → ℝ) (k : I) {t : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ i,0≤x i ∧ x i≤t)
    (ts : t<total x) (s1 : total x≤1)
    {f : Bundle I → ℝ} (hf : Admissible f) :
    (∃ u v, ExactValue (fun p => HasMarginals p x) f u ∧
      ExactValue (fun q => IsPI q x) f v ∧ v=retained (total x) t*u) ↔
      f empty=0 ∧ ∀ S,included S (bits (active x)) → (∃ i,S i=true) →
        f S=f (single k) := by
  have s0 := ht.trans ts
  constructor
  · rintro ⟨u,v,hu,hv,eq⟩
    obtain ⟨p,hp,ep⟩ := hu.1
    obtain ⟨hq,lower⟩ := fixed_marginal_uniform_witness x k ht hk hx s0 s1
    have lb := lower f hf p hp
    rw [ep,← eq] at lb
    have e : expect (maxDilutedLaw x t) f=retained (total x) t*expect p f := by
      rw [ep,← eq]
      exact le_antisymm (hv.2 _ hq) lb
    exact sharp_witness_eq_support x k ht hk hx ts s1 hp hf e
  · rintro ⟨zero,const⟩
    let c := f (single k)
    have c0 : 0≤c := hf.1 _
    have scaled {p : Law I} (hp : HasMarginals p x) : expect p f=c*expect p orAll :=
      expected_or_scale_on_active hp (fun i => (hx i).1) zero const
    obtain ⟨⟨p,hp,ep⟩,pu,⟨q,hq,eq⟩,qu⟩ := orAll_two_exact_values x k ht hk hx s0 s1
    refine ⟨c*total x,c*(total x-t*(total x-t)),⟨⟨p,hp,?_⟩,?_⟩,
      ⟨⟨q,hq,?_⟩,?_⟩,?_⟩
    · rw [scaled hp,ep]
    · intro p' hp'
      rw [scaled hp']
      exact mul_le_mul_of_nonneg_left (pu p' hp') c0
    · rw [scaled hq.toHasMarginals,eq]
    · intro q' hq'
      rw [scaled hq'.toHasMarginals]
      exact mul_le_mul_of_nonneg_left (qu q' hq') c0
    · unfold retained
      field_simp [s0.ne']
      <;> ring

#print axioms atom_zero_outside_active
#print axioms expected_or_scale_on_active
#print axioms fixed_marginal_extremizers_iff
end
end MathProofs.CorrelationGapFinite
