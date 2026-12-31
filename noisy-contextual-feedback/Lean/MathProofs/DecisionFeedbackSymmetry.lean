import MathProofs.DecisionFeedbackCore
namespace DecisionFeedback
open Finset
noncomputable section
variable {X B M : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype M] [DecidableEq M] [Nonempty M]

abbrev Incidence (X : Type) [DecidableEq X] (k : ℕ) :=
  {i : Finset X × X // i.1.card = k ∧ i.2 ∈ i.1}

def relabel {k : ℕ} (p : Equiv.Perm X) (i : Incidence X k) : Incidence X k :=
  ⟨(i.val.1.image p,p i.val.2),by rw [card_image_of_injective _ p.injective];exact i.prop.1,
    mem_image_of_mem _ i.prop.2⟩

theorem relabel_mul {k : ℕ} (p q : Equiv.Perm X) (i : Incidence X k) :
    relabel (p*q) i = relabel p (relabel q i) := by
  apply Subtype.ext
  apply Prod.ext
  · simp only [relabel,image_image,Equiv.Perm.mul_apply];rfl
  · rfl

theorem relabel_one {k : ℕ} (i : Incidence X k) : relabel (1:Equiv.Perm X) i=i := by
  apply Subtype.ext
  apply Prod.ext
  · simp [relabel]
  · rfl

def incidencePerm {k : ℕ} (p : Equiv.Perm X) : Equiv.Perm (Incidence X k) where
  toFun := relabel p
  invFun := relabel p⁻¹
  left_inv i := by rw [←relabel_mul,inv_mul_cancel,relabel_one]
  right_inv i := by rw [←relabel_mul,mul_inv_cancel,relabel_one]

/-- Extend a bijection of marked candidate sets to a permutation of the entire universe. -/
theorem incidence_transitive {k : ℕ} (i j : Incidence X k) :
    ∃ p : Equiv.Perm X, relabel p i=j := by
  classical
  let H:=i.val.1;let K:=j.val.1
  let x : {a // a∈H}:=⟨i.val.2,i.prop.2⟩
  let y : {a // a∈K}:=⟨j.val.2,j.prop.2⟩
  let e : {a // a∈H} ≃ {a // a∈K}:=equivOfCardEq (i.prop.1.trans j.prop.1.symm)
  let E:=e.trans (Equiv.swap (e x) y)
  have Ex : E x=y := by simp [E]
  let p:=E.extendSubtype
  refine ⟨p,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change H.image p=K
    ext z
    constructor
    · rintro hz
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hz
      rw [show p a=(E ⟨a,ha⟩).val from Equiv.extendSubtype_apply_of_mem E a ha]
      exact (E ⟨a,ha⟩).prop
    · intro hz
      let a:=E.symm ⟨z,hz⟩
      apply mem_image.mpr
      refine ⟨a.val,a.prop,?_⟩
      rw [show p a.val=(E a).val from Equiv.extendSubtype_apply_of_mem E a.val a.prop]
      exact congrArg Subtype.val (E.apply_symm_apply ⟨z,hz⟩)
  · change p x.val=y.val
    rw [show p x.val=(E x).val from Equiv.extendSubtype_apply_of_mem E x.val x.prop,Ex]

def transported (p : Protocol X B M) (σ : Equiv.Perm X) : Protocol X B M where
  feedback H := p.feedback (H.image σ)
  encoder b x := p.encoder b (σ x)
  decoder H b z := σ.symm (p.decoder (H.image σ) b z)

theorem transported_payoff (p : Protocol X B M) (σ : Equiv.Perm X) (H : Finset X) (x : X) :
    payoff (transported p σ) H x = payoff p (H.image σ) (σ x) := by
  simp [payoff,decoded,transported,Equiv.symm_apply_eq]

def incPay {k : ℕ} (p : Protocol X B M) (i : Incidence X k) : ℝ :=
  payoff p i.val.1 i.val.2

def uniformScore {k : ℕ} (p : Protocol X B M) : ℝ :=
  (∑ i : Incidence X k,incPay p i)/(Fintype.card (Incidence X k):ℝ)

def seedScore {k : ℕ} (p : Protocol X B M) (i : Incidence X k) : ℝ :=
  (∑ σ : Equiv.Perm X, incPay p (relabel σ i))/(Fintype.card (Equiv.Perm X):ℝ)

theorem seedScore_constant {k : ℕ} (p : Protocol X B M) (i j : Incidence X k) :
    seedScore p i=seedScore p j := by
  obtain ⟨σ,h⟩:=incidence_transitive i j
  rw [←h]
  unfold seedScore
  simp_rw [←relabel_mul]
  congr 1
  exact (Equiv.sum_comp (Equiv.mulRight σ) (fun q : Equiv.Perm X=>incPay p (relabel q i))).symm

theorem seedScore_sum {k : ℕ} (p : Protocol X B M) :
    (∑ i : Incidence X k,seedScore p i)=∑ i : Incidence X k,incPay p i := by
  have cp : 0 < (Fintype.card (Equiv.Perm X):ℝ) := by exact_mod_cast Fintype.card_pos
  unfold seedScore
  rw [←sum_div,sum_comm]
  have H (σ : Equiv.Perm X) : (∑ i : Incidence X k,incPay p (relabel σ i))=
    ∑ i : Incidence X k,incPay p i :=
    Equiv.sum_comp (incidencePerm σ) (incPay p)
  simp_rw [H]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ cp.ne']

theorem seedScore_exact {k : ℕ} (p : Protocol X B M) (i : Incidence X k) :
    seedScore p i=uniformScore (k:=k) p := by
  letI : Nonempty (Incidence X k):=⟨i⟩
  have cp : 0 < (Fintype.card (Incidence X k):ℝ) := by exact_mod_cast Fintype.card_pos
  have h:=seedScore_sum (k:=k) p
  simp_rw [fun j : Incidence X k=>seedScore_constant p j i] at h
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  unfold uniformScore
  exact (eq_div_iff cp.ne').mpr (by linarith [h])

/-- The randomized actual protocol formed by a uniform permutation equalizes
all incidences, including context families not closed under permutations. -/
theorem actual_uniform_seed {k : ℕ} (p : Protocol X B M) (i : Incidence X k) :
    (∑ σ : Equiv.Perm X,payoff (transported p σ) i.val.1 i.val.2)/
      (Fintype.card (Equiv.Perm X):ℝ)=uniformScore (k:=k) p := by
  simp_rw [transported_payoff]
  exact seedScore_exact p i

abbrev Context (X : Type) (k : ℕ) := {H : Finset X // H.card=k}

def incEquivSigma (k : ℕ) : Incidence X k ≃ (Σ H : Context X k,{x // x∈H.val}) where
  toFun i := ⟨⟨i.val.1,i.prop.1⟩,⟨i.val.2,i.prop.2⟩⟩
  invFun i := ⟨(i.1.val,i.2.val),i.1.prop,i.2.prop⟩
  left_inv i := by cases i; rfl
  right_inv i := by cases i; rfl

theorem inc_sum_context {k : ℕ} (p : Protocol X B M) :
    (∑ i : Incidence X k,incPay p i)=∑ H : Context X k,((successes p H.val).card:ℝ) := by
  rw [←Equiv.sum_comp (incEquivSigma (X:=X) k).symm (incPay p),Fintype.sum_sigma]
  apply sum_congr rfl;intro H _
  change (∑ x : {x // x∈H.val},payoff p H.val x.val)=_
  rw [←sum_subtype H.val (fun _=>Iff.rfl),payoff_sum]

theorem context_card (k : ℕ) :
    Fintype.card (Context X k)=(Fintype.card X).choose k := by
  rw [Fintype.card_subtype]
  have H : (univ.filter (fun H : Finset X=>H.card=k))=(univ : Finset X).powersetCard k := by
    ext s;simp [mem_powersetCard]
  rw [H,card_powersetCard,card_univ]

theorem incidence_card (k : ℕ) :
    Fintype.card (Incidence X k) = (Fintype.card X).choose k * k := by
  rw [Fintype.card_congr (incEquivSigma (X:=X) k),Fintype.card_sigma]
  simp_rw [Fintype.card_coe,fun H : Context X k=>H.prop]
  rw [sum_const,card_univ,nsmul_eq_mul,context_card]
  rfl

#print axioms incidence_transitive
#print axioms actual_uniform_seed
#print axioms inc_sum_context
#print axioms incidence_card
end
end DecisionFeedback
