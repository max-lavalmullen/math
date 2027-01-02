import MathProofs.DecisionDispatchMomentConverse
import Mathlib.Data.Fintype.Sum
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
/-- Equal-size subsets are related by a permutation, by extension of a
bijection of the two finite subtypes. -/
theorem subset_permutation (S T:Finset J) (h:S.card=T.card):
    ∃ τ:Equiv.Perm J,S.image τ=T:=by
  classical
  obtain ⟨e⟩:Nonempty (S≃T):=Fintype.card_eq.mp (by simpa using h)
  let f:J→J:=fun i=>if hi:i∈S then (e ⟨i,hi⟩:J) else i
  have inj:Set.InjOn f (↑S:Set J):=by
    intro i hi j hj E
    have I:i∈S:=hi
    have J':j∈S:=hj
    simp only [f,dif_pos I,dif_pos J'] at E
    exact congrArg Subtype.val (e.injective (Subtype.ext E))
  obtain ⟨g,hg⟩:=Finset.exists_equiv_extend_of_card_eq (t:=univ) (by simp)
    (subset_univ (image f S)) inj
  let τ:Equiv.Perm J:=g.trans (Equiv.subtypeUnivEquiv fun i=>mem_univ i)
  refine ⟨τ,?_⟩
  ext j
  constructor
  · intro H
    obtain ⟨i,hi,E⟩:=mem_image.mp H
    have Q:τ i=f i:=hg i hi
    rw [Q] at E
    rw [←E]
    simpa [f,hi] using (e ⟨i,hi⟩).property
  · intro hj
    let i:=e.symm ⟨j,hj⟩
    refine mem_image.mpr ⟨i.val,i.property,?_⟩
    have Q:τ i.val=f i.val:=hg i.val i.property
    rw [Q]
    simp [f,i.property,i]
theorem orbit_walsh_invariance (μ:Ω→ℝ) (F:Ω→J→Bool) (S T:Finset J) (h:S.card=T.card):
    (∑ w:Ω×(Equiv.Perm J)×Bool,orbitMass (J:=J) μ w*walsh S (orbitFact F w))=
    ∑ w:Ω×(Equiv.Perm J)×Bool,orbitMass (J:=J) μ w*walsh T (orbitFact F w) := by
  obtain ⟨τ,E⟩:=subset_permutation S T h
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl;intro ω _
  simp only [Fintype.sum_prod_type]
  rw [←Equiv.sum_comp (Equiv.mulRight τ) (fun σ:Equiv.Perm J=>∑ b:Bool,
    orbitMass (J:=J) μ (ω,σ,b)*walsh S (orbitFact F (ω,σ,b)))]
  apply sum_congr rfl;intro σ _
  apply sum_congr rfl;intro b _
  have H:walsh S (orbitFact F (ω,σ*τ,b))=walsh T (orbitFact F (ω,σ,b)):=by
    rw [←E];unfold walsh
    rw [prod_image (fun i _ j _ h=>τ.injective h)]
    apply prod_congr rfl;intro i _
    simp [orbitFact,Equiv.Perm.mul_apply]
  change orbitMass μ (ω,σ*τ,b)*walsh S (orbitFact F (ω,σ*τ,b))=_
  rw [H];rfl
theorem orbit_odd_moment_zero (μ:Ω→ℝ) (F:Ω→J→Bool) (S:Finset J) (ho:Odd S.card):
    (∑ w:Ω×(Equiv.Perm J)×Bool,orbitMass (J:=J) μ w*walsh S (orbitFact F w))=0:=by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,orbitMass,orbitFact,if_true,if_false,Bool.false_eq_true]
  apply sum_eq_zero;intro ω _
  apply sum_eq_zero;intro σ _
  change μ ω/(2*(Fintype.card (Equiv.Perm J):ℝ))*walsh S (fun i=>F ω (σ i))+μ ω/(2*(Fintype.card (Equiv.Perm J):ℝ))*walsh S (fun i=> !(F ω (σ i)))=0
  rw [walsh_global_flip,ho.neg_one_pow];ring
theorem orbit_even_power_preserved (μ:Ω→ℝ) (F:Ω→J→Bool) (p:ℕ) (ev:Even p):
    (∑ w:Ω×(Equiv.Perm J)×Bool,orbitMass (J:=J) μ w*(∑ i,bitSign (orbitFact F w i))^p)=
    ∑ ω,μ ω*(∑ i,bitSign (F ω i))^p:=by
  have H(ω:Ω) (σ:Equiv.Perm J) (b:Bool):
      (∑ i,bitSign (orbitFact F (ω,σ,b) i))^p=(∑ i,bitSign (F ω i))^p:=by
    cases b
    · simp only [orbitFact,Bool.false_eq_true,if_false,bit_sign_not,sum_neg_distrib,ev.neg_pow]
      rw [Equiv.sum_comp σ (fun i=>bitSign (F ω i))]
    · change (∑ i,bitSign (F ω (σ i)))^p=_
      rw [Equiv.sum_comp σ (fun i=>bitSign (F ω i))]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,H,orbitMass,Fintype.sum_bool]
  apply sum_congr rfl;intro ω _
  rw [sum_const,card_univ,nsmul_eq_mul]
  have P:0<(Fintype.card (Equiv.Perm J):ℝ):=by exact_mod_cast Fintype.card_pos (α:=Equiv.Perm J)
  field_simp;ring
#print axioms subset_permutation
#print axioms orbit_walsh_invariance
#print axioms orbit_odd_moment_zero
#print axioms orbit_even_power_preserved
end
end DecisionDispatch
