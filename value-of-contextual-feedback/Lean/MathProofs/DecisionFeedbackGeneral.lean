import MathProofs.DecisionFeedbackCoverage
namespace DecisionFeedback
open Finset
noncomputable section
variable {X B M : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype M] [DecidableEq M] [Nonempty M]

def bestEncoder (k:ℕ) : B→X→M :=
  Classical.choose (exists_max_image univ (fun e:B→X→M=>uniformScore (k:=k) (greedy e)) univ_nonempty)

def generalValue (k:ℕ) : ℝ := uniformScore (k:=k) (greedy (bestEncoder (X:=X) (B:=B) (M:=M) k))

theorem greedy_uniform_upper (p:Protocol X B M) (k:ℕ) :
    uniformScore (k:=k) p≤uniformScore (k:=k) (greedy p.encoder) := by
  unfold uniformScore
  rw [inc_sum_context,inc_sum_context]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro H _
  exact_mod_cast greedy_optimal p H.val

theorem complete_family_upper (p:Protocol X B M) (k:ℕ) :
    uniformScore (k:=k) p≤generalValue (X:=X) (B:=B) (M:=M) k := by
  apply (greedy_uniform_upper p k).trans
  unfold generalValue bestEncoder
  exact (Classical.choose_spec (exists_max_image univ (fun e:B→X→M=>uniformScore (k:=k) (greedy e)) univ_nonempty)).2 p.encoder (mem_univ _)

theorem complete_family_randomized_optimum (k:ℕ) :
    ∃ p:Protocol X B M,∀ i:Incidence X k,
      (∑ σ:Equiv.Perm X,payoff (transported p σ) i.val.1 i.val.2)/
       (Fintype.card (Equiv.Perm X):ℝ)=generalValue (X:=X) (B:=B) (M:=M) k := by
  refine ⟨greedy (bestEncoder k),fun i=>?_⟩
  exact actual_uniform_seed _ i

/-- A family of feedback-indexed encoders is a perfect hash family precisely
when its best branch can recognize every element of each candidate set. -/
theorem perfect_hash_greedy (e:B→X→M) (H:Finset X) :
    successes (greedy e) H=H ↔ ∃ b:B,Set.InjOn (e b) ↑H := by
  constructor
  · intro h
    refine ⟨bestFeedback e H,?_⟩
    apply card_image_iff.mp
    change branchScore e H (bestFeedback e H)=H.card
    rw [←greedy_count,h]
  · rintro ⟨b,hb⟩
    apply eq_of_subset_of_card_le (filter_subset _ _)
    change H.card≤(successes (greedy e) H).card
    rw [greedy_count]
    have E : H.card=branchScore e H b := (card_image_of_injOn hb).symm
    rw [E]
    exact bestFeedback_max e H b

theorem protocol_perfect_hash (p:Protocol X B M) (H:Finset X) :
    successes p H=H → Set.InjOn (p.encoder (p.feedback H)) ↑H := by
  intro H'
  have S:=successes_inj p H
  rwa [H'] at S

theorem full_correct_iff (p:Protocol X B M) (H:Finset X) :
    (∀ x∈H,decoded p H x=x) ↔ successes p H=H := by
  constructor
  · intro C
    ext x
    simp [successes,C]
    exact fun hx=>C x hx
  · intro C x hx
    have h:x∈successes p H:=by rwa [C]
    exact (mem_filter.mp h).2

theorem family_zero_error (family:Finset (Finset X)) :
    (∃ p:Protocol X B M,∀ H∈family,∀ x∈H,decoded p H x=x) ↔
      ∃ e:B→X→M,∀ H∈family,∃ b:B,Set.InjOn (e b) ↑H := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p.encoder,fun H hH=>⟨p.feedback H,protocol_perfect_hash p H ((full_correct_iff p H).1 (hp H hH))⟩⟩
  · rintro ⟨e,he⟩
    exact ⟨greedy e,fun H hH=>(full_correct_iff _ H).2 ((perfect_hash_greedy e H).2 (he H hH))⟩

#print axioms complete_family_upper
#print axioms complete_family_randomized_optimum
#print axioms perfect_hash_greedy
#print axioms family_zero_error
end
end DecisionFeedback
