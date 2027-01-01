import MathProofs.DecisionDispatchPowerMoments
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
theorem tuple_parity_injective_image (p:ℕ) (f:Fin p→J) (hf:Function.Injective f):
    tupleParity p f=univ.image f := by
  induction p with
  | zero => simp [tupleParity]
  | succ p ih =>
    have h':Function.Injective (fun i:Fin p=>f i.succ):=hf.comp (Fin.succ_injective p)
    rw [tupleParity,ih _ h',toggleSet,if_neg]
    · ext x
      simp only [mem_insert,mem_image,mem_univ,true_and]
      constructor
      · rintro (rfl|⟨i,rfl⟩)
        · exact ⟨0,rfl⟩
        · exact ⟨i.succ,rfl⟩
      · rintro ⟨i,rfl⟩
        rcases Fin.eq_zero_or_eq_succ i with h|⟨j,h⟩
        · exact Or.inl (congrArg f h)
        · exact Or.inr ⟨j,(congrArg f h).symm⟩
    · intro H
      obtain ⟨i,_,E⟩:=mem_image.mp H
      have Q:=hf E
      exact Fin.succ_ne_zero i Q
theorem tuple_parity_injective_card (p:ℕ) (f:Fin p→J) (hf:Function.Injective f):
    (tupleParity p f).card=p := by
  rw [tuple_parity_injective_image p f hf,card_image_of_injective _ hf,card_univ,Fintype.card_fin]
/-- Exchangeability at the level of subset moments and matching the total
sign powers imply all low-order Walsh moments vanish. -/
theorem exchangeable_power_converse (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ)
    (ps:∑ ω,μ ω=1)
    (sym:∀ S T:Finset J,S.card=T.card→
      (∑ ω,μ ω*walsh S (F ω))=∑ ω,μ ω*walsh T (F ω))
    (powers:∀ p:ℕ,p≤k→(∑ ω,μ ω*(∑ i:J,bitSign (F ω i))^p)=
      ∑ x:J→Bool,uniformFacts x*(∑ i:J,bitSign (x i))^p):
    momentsUniform μ F k := by
  intro S hn hS
  let M(T:Finset J):ℝ:=∑ ω,μ ω*walsh T (F ω)
  let I(T:Finset J):ℝ:=∑ x:J→Bool,uniformFacts x*walsh T x
  have diff (p:ℕ) (hp:p≤k):∑ f:Fin p→J,(M (tupleParity p f)-I (tupleParity p f))=0:=by
    have H:=powers p hp
    simp_rw [sum_sign_power,mul_sum] at H
    rw [sum_comm (s:=univ) (t:=univ)] at H
    -- H is the equality of the two tuple sums after transposition.
    have E:(∑ x:J→Bool,∑ f:Fin p→J,uniformFacts x*walsh (tupleParity p f) x)=
        ∑ f:Fin p→J,I (tupleParity p f):=sum_comm
    change (∑ f:Fin p→J,M (tupleParity p f))= _ at H
    rw [E] at H
    rw [sum_sub_distrib,H,sub_self]
  have claim:∀ p:ℕ,p≤k→∀ T:Finset J,T.card=p→T.Nonempty→M T=0:=by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp T ht htne
      have hpos:0<p:=by rw [←ht];exact card_pos.mpr htne
      let E:Finset (Fin p→J):=univ.filter fun f=>(tupleParity p f).card=p
      have one:E.Nonempty:=by
        have he:Nonempty (Fin p ≃ T):=Fintype.card_eq.mp (by simp [ht])
        obtain ⟨e⟩:=he
        let f:Fin p→J:=fun i=>e i
        have hf:Function.Injective f:=Subtype.coe_injective.comp e.injective
        exact ⟨f,mem_filter.mpr ⟨mem_univ _,tuple_parity_injective_card p f hf⟩⟩
      have term(f:Fin p→J):M (tupleParity p f)-I (tupleParity p f)=if f∈E then M T else 0:=by
        by_cases H:(tupleParity p f).card=p
        · have ne:(tupleParity p f).Nonempty:=card_pos.mp (by omega)
          have Z:I (tupleParity p f)=0:=walsh_uniform_zero _ ne
          have E':M (tupleParity p f)=M T:=sym _ _ (H.trans ht.symm)
          rw [E',Z,sub_zero]
          simp [E,H]
        · have lt:(tupleParity p f).card<p:=lt_of_le_of_ne (tuple_parity_card p f) H
          by_cases H0:(tupleParity p f)=∅
          · have N:f∉E:=by simp [E,H]
            rw [if_neg N,H0]
            simp [M,I,walsh,ps,uniform_facts_sum]
          · have ne: (tupleParity p f).Nonempty:=nonempty_iff_ne_empty.mpr H0
            have Z:M (tupleParity p f)=0:=ih _ lt (lt.le.trans hp) _ rfl ne
            have U:I (tupleParity p f)=0:=walsh_uniform_zero _ ne
            simp [E,H,Z,U]
      have D:=diff p hp
      simp_rw [term] at D
      rw [sum_ite_mem] at D
      simp only [univ_inter,sum_const,nsmul_eq_mul] at D
      exact (mul_eq_zero.mp D).resolve_left (by exact_mod_cast (card_pos.mpr one).ne')
  exact claim S.card hS S rfl hn
#print axioms tuple_parity_injective_image
#print axioms tuple_parity_injective_card
#print axioms exchangeable_power_converse
end
end DecisionDispatch
