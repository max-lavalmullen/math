import MathProofs.DecisionCapacityAlphabetBudget
namespace DecisionCapacity
open Finset
noncomputable section
variable {K X A : Type} [Fintype K] [Fintype X] [Fintype A]
  [DecidableEq K] [DecidableEq X] [DecidableEq A] [Nonempty K] [Nonempty A]

/-- A genuine variable-alphabet architecture with ordinary stochastic kernels.
The finite seed is shared, chooses the alphabet size, and is independent of type
and observation. Cardinality cost, not communication bit length. -/
def VariableAlphabetPass (N:ℕ) (W:K→X→A→ℝ) (B R:ℝ) : Prop :=
  ∃ (U:Type) (I:Fintype U) (π:U→ℝ) (m:U→Fin N)
      (E:(u:U)→X→Fin ((m u).val+1)→ℝ)
      (D:(u:U)→Fin ((m u).val+1)→A→ℝ),
    (∀ u,0≤π u)∧(@Finset.univ U I).sum π=1∧
    (@Finset.univ U I).sum (fun u=>π u*((m u).val+1:ℝ))≤B∧
    (∀ u x z,0≤E u x z)∧(∀ u x,∑ z,E u x z=1)∧
    (∀ u z a,0≤D u z a)∧(∀ u z,∑ a,D u z a=1)∧
    ∀ k,R≤(@Finset.univ U I).sum (fun u=>π u*payoff W (E u) (D u) k)

theorem variable_operational_iff (N:ℕ) [Nonempty (Fin N)] (W:K→X→A→ℝ) (B R:ℝ) :
    VariableAlphabetPass N W B R ↔ AlphabetPass N W B R := by
  classical
  constructor
  · rintro ⟨U,I,π,m,E,D,PN,PS,PB,EN,ES,DN,DS,V⟩
    letI:=I
    have NE : Nonempty U := by
      by_contra! h
      letI : IsEmpty U:=not_nonempty_iff.mp h
      simp at PS
    letI:=NE
    apply (expected_alphabet_price N W B R).2
    refine ⟨?_,fun q hq l L=>?_⟩
    · calc
        1 = ∑ u,π u*1 := by simp [PS]
        _ ≤ ∑ u,π u*((m u).val+1:ℝ) := sum_le_sum fun u _=>mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) (m u).val]) (PN u)
        _ ≤ _ := PB
    · obtain ⟨QN,QS⟩:=hq
      let Xv : U→ℝ := fun u=>∑ k,q k*payoff W (E u) (D u) k
      let cv : U→ℝ := fun u=>(m u).val+1
      let f : U→ℝ := fun u=>Xv u-l*cv u
      have H1 : R≤∑ u,π u*Xv u := by
        calc
          R = ∑ k,q k*R := by rw [←sum_mul,QS,one_mul]
          _ ≤ ∑ k,q k*(∑ u,π u*payoff W (E u) (D u) k) :=
            sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (V k) (QN k)
          _ = _ := by
            unfold Xv
            simp_rw [mul_sum]
            rw [sum_comm]
            apply sum_congr rfl;intro u _
            apply sum_congr rfl;intro k _;ring
      have H2 : ∑ u,π u*cv u≤B:=PB
      have H3 : R-l*B≤∑ u,π u*f u:=by
        unfold f
        simp_rw [mul_sub,sum_sub_distrib]
        have E : (∑ u,π u*(l*cv u))=l*(∑ u,π u*cv u):=by rw [mul_sum];apply sum_congr rfl;intro u _;ring
        rw [E]
        exact sub_le_sub H1 (mul_le_mul_of_nonneg_left H2 L)
      obtain ⟨u,_,hu⟩:=exists_max_image univ f univ_nonempty
      have J : (∑ j,π j*f j)≤f u:=by
        calc
          _ ≤ ∑ j,π j*f u:=sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hu j (mem_univ _)) (PN j)
          _ = _ :=by rw [←sum_mul,PS,one_mul]
      obtain ⟨d,hd⟩:=prior_book_bound W q (E u) (D u) (EN u) (ES u) (DN u) (DS u)
      exact ⟨m u,d,(H3.trans J).trans (sub_le_sub_right hd _)⟩
  · rintro ⟨π,⟨PN,PS⟩,PB,V⟩
    let E : (p:AlphabetPlan X A N)→X→Fin (p.1.val+1)→ℝ:=fun p x z=>if z=p.2.1 x then 1 else 0
    let D : (p:AlphabetPlan X A N)→Fin (p.1.val+1)→A→ℝ:=fun p z a=>if a=p.2.2 z then 1 else 0
    refine ⟨AlphabetPlan X A N,inferInstance,π,fun p=>p.1,E,D,PN,PS,PB,?_,?_,?_,?_,fun k=>?_⟩
    · intro p x z;unfold E;split <;> norm_num
    · intro p x;simp [E]
    · intro p z a;unfold D;split <;> norm_num
    · intro p z;simp [D]
    · simp_rw [E,D,pure_kernel_identity];exact V k

#print axioms variable_operational_iff
end
end DecisionCapacity
