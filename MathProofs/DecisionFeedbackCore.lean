import Mathlib
namespace DecisionFeedback
open Finset
noncomputable section
variable {X B M : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype M] [DecidableEq M] [Nonempty M]

/-- Decoder sees the candidate set H, sends one feedback symbol; encoder sees
only x and this symbol. The final decoder sees H and both messages. -/
structure Protocol (X B M : Type) where
  feedback : Finset X → B
  encoder : B → X → M
  decoder : Finset X → B → M → X

def decoded (p : Protocol X B M) (H : Finset X) (x : X) : X :=
  p.decoder H (p.feedback H) (p.encoder (p.feedback H) x)

def successes (p : Protocol X B M) (H : Finset X) : Finset X :=
  H.filter fun x => decoded p H x = x

def payoff (p : Protocol X B M) (H : Finset X) (x : X) : ℝ :=
  if decoded p H x = x then 1 else 0

def label (e : B → X → M) (x : X) : B → M := fun b => e b x

def branchScore (e : B → X → M) (H : Finset X) (b : B) : ℕ :=
  (H.image (e b)).card

def goodCount (e : B → X → M) (H : Finset X) : ℕ :=
  if 1 < (H.image (label e)).card then 2 else 1

theorem successes_inj (p : Protocol X B M) (H : Finset X) :
    Set.InjOn (p.encoder (p.feedback H)) ↑(successes p H) := by
  intro x hx y hy h
  have sx:= (mem_filter.mp (show x ∈ successes p H from hx)).2
  have sy:= (mem_filter.mp (show y ∈ successes p H from hy)).2
  change decoded p H x = x at sx
  change decoded p H y = y at sy
  unfold decoded at sx sy
  rw [h] at sx
  exact sx.symm.trans sy

theorem count_le_branch (p : Protocol X B M) (H : Finset X) :
    (successes p H).card ≤ branchScore p.encoder H (p.feedback H) := by
  unfold branchScore
  rw [←card_image_of_injOn (successes_inj p H)]
  apply card_le_card
  exact image_subset_image (filter_subset _ _)

theorem branch_le_labels (e : B → X → M) (H : Finset X) (b : B) :
    branchScore e H b ≤ (H.image (label e)).card := by
  unfold branchScore
  have h : H.image (e b)=(H.image (label e)).image (fun a=>a b) := by
    rw [image_image];rfl
  rw [h];exact card_image_le

theorem branch_le_size (e : B → X → M) (H : Finset X) (b : B) :
    branchScore e H b ≤ min H.card (Fintype.card M) := by
  exact le_min card_image_le (card_le_univ _)

def bestFeedback (e : B → X → M) (H : Finset X) : B :=
  Classical.choose (exists_max_image univ (branchScore e H) univ_nonempty)

theorem bestFeedback_max (e : B → X → M) (H : Finset X) (b : B) :
    branchScore e H b ≤ branchScore e H (bestFeedback e H) := by
  exact (Classical.choose_spec (exists_max_image univ (branchScore e H) univ_nonempty)).2 b (mem_univ _)

def representative (e : B → X → M) (H : Finset X) (b : B) (z : M) : X :=
  if h : ∃ x ∈ H, e b x = z then Classical.choose h else Classical.choice ‹Nonempty X›

theorem representative_ok (e : B → X → M) (H : Finset X) (b : B) (z : M)
    (h : z ∈ H.image (e b)) : representative e H b z ∈ H ∧
    e b (representative e H b z) = z := by
  have ex : ∃ x ∈ H,e b x=z := mem_image.mp h
  rw [representative,dif_pos ex]
  exact Classical.choose_spec ex

def greedy (e : B → X → M) : Protocol X B M where
  feedback := bestFeedback e
  encoder := e
  decoder := representative e

theorem greedy_image (e : B → X → M) (H : Finset X) :
    (successes (greedy e) H).image (e (bestFeedback e H)) =
      H.image (e (bestFeedback e H)) := by
  apply Subset.antisymm
  · exact image_subset_image (filter_subset _ _)
  · intro z hz
    obtain ⟨hx,he⟩:=representative_ok e H (bestFeedback e H) z hz
    refine mem_image.mpr ⟨representative e H (bestFeedback e H) z,?_ ,he⟩
    apply mem_filter.mpr
    refine ⟨hx,?_⟩
    change representative e H (bestFeedback e H)
      (e (bestFeedback e H) (representative e H (bestFeedback e H) z)) =
      representative e H (bestFeedback e H) z
    rw [he]

theorem greedy_count (e : B → X → M) (H : Finset X) :
    (successes (greedy e) H).card = branchScore e H (bestFeedback e H) := by
  unfold branchScore
  rw [←greedy_image e H]
  symm
  exact card_image_of_injOn (successes_inj (greedy e) H)

theorem greedy_optimal (p : Protocol X B M) (H : Finset X) :
    (successes p H).card ≤ (successes (greedy p.encoder) H).card := by
  rw [greedy_count]
  exact (count_le_branch p H).trans (bestFeedback_max p.encoder H (p.feedback H))

theorem label_split_iff (e : B → X → M) (H : Finset X) :
    1 < (H.image (label e)).card ↔ ∃ b:B,1 < branchScore e H b := by
  constructor
  · intro h
    obtain ⟨a,ha,c,hc,hac⟩:=one_lt_card.mp h
    obtain ⟨x,hx,rfl⟩:=mem_image.mp ha
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hc
    have ex : ∃ b:B,e b x≠e b y := by
      by_contra hn;push_neg at hn
      apply hac;funext b;exact hn b
    obtain ⟨b,hb⟩:=ex
    exact ⟨b,one_lt_card.mpr ⟨e b x,mem_image_of_mem _ hx,e b y,mem_image_of_mem _ hy,hb⟩⟩
  · rintro ⟨b,hb⟩
    exact hb.trans_le (branch_le_labels e H b)

theorem capped_count (e : B → X → M) (H : Finset X) (HN : H.Nonempty)
    (CAP : H.card ≤ 2 ∨ Fintype.card M ≤ 2) :
    (successes (greedy e) H).card = goodCount e H := by
  rw [greedy_count]
  have up : branchScore e H (bestFeedback e H)≤2 := by
    rcases CAP with cap|cap
    · exact (branch_le_size e H _).trans (min_le_left _ _) |>.trans cap
    · exact (branch_le_size e H _).trans (min_le_right _ _) |>.trans cap
  have lo : 0 < branchScore e H (bestFeedback e H) := by
    exact card_pos.mpr (HN.image _)
  unfold goodCount
  split_ifs with h
  · obtain ⟨b,hb⟩:=(label_split_iff e H).mp h
    have lb:=bestFeedback_max e H b
    omega
  · have lb:=branch_le_labels e H (bestFeedback e H)
    omega

theorem capped_upper (p : Protocol X B M) (H : Finset X) (HN : H.Nonempty)
    (CAP : H.card ≤ 2 ∨ Fintype.card M ≤ 2) :
    (successes p H).card ≤ goodCount p.encoder H := by
  rw [←capped_count p.encoder H HN CAP]
  exact greedy_optimal p H

theorem payoff_sum (p : Protocol X B M) (H : Finset X) :
    (∑ x ∈ H,payoff p H x) = ((successes p H).card:ℝ) := by
  unfold payoff successes
  rw [←sum_filter];simp

#print axioms greedy_count
#print axioms label_split_iff
#print axioms capped_count
#print axioms capped_upper
#print axioms payoff_sum
end
end DecisionFeedback
