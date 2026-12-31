import MathProofs.DecisionFeedbackSymmetry
namespace DecisionFeedback
open Finset
noncomputable section
variable {X B M : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype M] [DecidableEq M] [Nonempty M]

theorem context_encoder_attained (H:Finset X) :
    ∃ e:X→M,(H.image e).card=min H.card (Fintype.card M) := by
  classical
  obtain ⟨S,HS,SC⟩:=exists_subset_card_eq (s:=H) (n:=min H.card (Fintype.card M)) (min_le_left _ _)
  have C : Fintype.card {x // x∈S}≤Fintype.card M := by
    rw [Fintype.card_coe,SC];exact min_le_right _ _
  let E : {x // x∈S}→M := fun x=>(Fintype.equivFin M).symm (Fin.castLE C (Fintype.equivFin {x // x∈S} x))
  have inj : Function.Injective E := by
    intro x y h
    apply (Fintype.equivFin {x // x∈S}).injective
    apply Fin.ext
    have z:Fin.castLE C (Fintype.equivFin {x // x∈S} x)=Fin.castLE C (Fintype.equivFin {x // x∈S} y):=
      (Fintype.equivFin M).symm.injective h
    exact congrArg (fun i:Fin (Fintype.card M)=>i.val) z
  let e : X→M:=fun x=>if h:x∈S then E ⟨x,h⟩ else Classical.choice ‹Nonempty M›
  have I : Set.InjOn e ↑S := by
    intro a ha b hb h
    have hA:a∈S:=ha
    have hB:b∈S:=hb
    simp only [e,dif_pos hA,dif_pos hB] at h
    exact congrArg Subtype.val (inj h)
  refine ⟨e,le_antisymm (le_min card_image_le (card_le_univ _)) ?_⟩
  rw [←SC,←card_image_of_injOn I]
  exact card_le_card (image_subset_image HS)

def oracleEncoder (H:Finset X) : X→M := Classical.choose (context_encoder_attained (M:=M) H)

def fullContextProtocol : Protocol X (Finset X) M :=
  greedy (oracleEncoder (X:=X) (M:=M))

theorem context_oracle_count (H:Finset X) :
    (successes (fullContextProtocol (X:=X) (M:=M)) H).card=min H.card (Fintype.card M) := by
  unfold fullContextProtocol
  rw [greedy_count]
  apply le_antisymm (branch_le_size _ _ _) ?_
  have h : branchScore (oracleEncoder (X:=X) (M:=M)) H H=min H.card (Fintype.card M) :=
    Classical.choose_spec (context_encoder_attained (M:=M) H)
  rw [←h]
  exact bestFeedback_max _ _ _

theorem general_context_count_upper (p:Protocol X B M) (H:Finset X) :
    (successes p H).card ≤ min H.card (Fintype.card M) :=
  (count_le_branch p H).trans (branch_le_size p.encoder H _)

theorem oracle_uniform_score (h:ℕ) (K:h+1≤Fintype.card X) :
    uniformScore (k:=h+1) (fullContextProtocol (X:=X) (M:=M)) =
      (min (h+1) (Fintype.card M):ℝ)/(h+1) := by
  unfold uniformScore
  rw [inc_sum_context,incidence_card]
  simp_rw [context_oracle_count,fun H:Context X (h+1)=>H.prop]
  rw [sum_const,card_univ,context_card,nsmul_eq_mul]
  push_cast
  have C : 0<((Fintype.card X).choose (h+1):ℝ):=by exact_mod_cast Nat.choose_pos K
  field_simp [C.ne']
  <;> ring

theorem context_known_oracle (h:ℕ) (K:h+1≤Fintype.card X) (i:Incidence X (h+1)) :
    (∑ σ:Equiv.Perm X,payoff (transported (fullContextProtocol (X:=X) (M:=M)) σ) i.val.1 i.val.2)/
     (Fintype.card (Equiv.Perm X):ℝ)=(min (h+1) (Fintype.card M):ℝ)/(h+1) := by
  rw [actual_uniform_seed,oracle_uniform_score h K]

#print axioms context_encoder_attained
#print axioms context_oracle_count
#print axioms general_context_count_upper
#print axioms context_known_oracle
end
end DecisionFeedback
