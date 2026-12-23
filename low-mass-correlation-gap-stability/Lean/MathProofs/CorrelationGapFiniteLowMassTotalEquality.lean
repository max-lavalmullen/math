import MathProofs.CorrelationGapFiniteLowMassExtremizers

namespace MathProofs.CorrelationGapFinite
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Complete equality characterization at the worst prescribed total mass,
including which marginal vectors and objectives can attain it. -/
theorem fixed_total_extremizers_iff (x : I → ℝ) (k : I) {t : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ i,0≤x i ∧ x i≤t)
    (s0 : 0<total x) (s1 : total x≤1)
    {f : Bundle I → ℝ} (hf : Admissible f) :
    (∃ u v, ExactValue (fun p => HasMarginals p x) f u ∧
      ExactValue (fun q => IsPI q x) f v ∧ 0<u ∧ v=(1-total x/4)*u) ↔
      t=total x/2 ∧ f empty=0 ∧ 0<f (single k) ∧
      ∀ S,included S (bits (active x)) → (∃ i,S i=true) → f S=f (single k) := by
  let s := total x
  have coeff : retained s t-(1-s/4)=(t-s/2)^2/s := by
    unfold retained
    field_simp [s0.ne']
    <;> ring
  have helper (h : t=s/2) : retained s t=1-s/4 := by
    rw [h,sub_self,zero_pow (by decide : (2:ℕ)≠0),zero_div] at coeff
    -- Only the left-hand side's t was rewritten; recover the original expression.
    rw [h]
    exact sub_eq_zero.mp coeff
  constructor
  · rintro ⟨u,v,hu,hv,upos,eq⟩
    obtain ⟨p,hp,ep⟩ := hu.1
    obtain ⟨hq,lower⟩ := fixed_marginal_uniform_witness x k ht hk hx s0 s1
    have l := lower f hf p hp
    rw [ep] at l
    have q := l.trans (hv.2 _ hq)
    rw [eq] at q
    have rho : retained s t≤1-s/4 := le_of_mul_le_mul_right q upos
    have sq0 : (t-s/2)^2/s≤0 := by rw [← coeff]; exact sub_nonpos.mpr rho
    have e : (t-s/2)^2=0 := le_antisymm
      (by simpa only [zero_mul] using (div_le_iff₀ s0).mp sq0) (sq_nonneg _)
    have half : t=s/2 := sub_eq_zero.mp (pow_eq_zero e)
    have ts : t<s := by rw [half]; linarith only [s0]
    have eq' : v=retained s t*u := by rw [helper half]; exact eq
    obtain ⟨zero,const⟩ := (fixed_marginal_extremizers_iff x k ht hk hx ts s1 hf).mp
      ⟨u,v,hu,hv,eq'⟩
    have he := expected_or_scale_on_active hp (fun i => (hx i).1) zero const
    have or0 : 0≤expect p orAll := Finset.sum_nonneg
      (fun S _ => mul_nonneg (hp.nonneg S) (hit_nonneg _ _))
    have cpos : 0<f (single k) := by
      by_contra! h
      have neg := mul_nonpos_of_nonpos_of_nonneg h or0
      rw [ep] at he
      linarith only [he,neg,upos]
    exact ⟨half,zero,cpos,const⟩
  · rintro ⟨half,zero,cpos,const⟩
    have ts : t<s := by rw [half]; linarith only [s0]
    obtain ⟨u,v,hu,hv,eq⟩ := (fixed_marginal_extremizers_iff x k ht hk hx ts s1 hf).mpr ⟨zero,const⟩
    let p₀ := singletonCompletion x
    have hp₀ : HasMarginals p₀ x := singletonCompletion_marginals x (fun i => (hx i).1) s1
    have E := expected_or_scale_on_active hp₀ (fun i => (hx i).1) zero const
    rw [singletonCompletion_or] at E
    have bound := hu.2 p₀ hp₀
    rw [E] at bound
    have upos := (mul_pos cpos s0).trans_le bound
    exact ⟨u,v,hu,hv,upos,by rw [helper half] at eq; exact eq⟩

#print axioms fixed_total_extremizers_iff
end
end MathProofs.CorrelationGapFinite
