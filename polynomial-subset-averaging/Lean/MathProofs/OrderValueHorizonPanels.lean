import MathProofs.OrderValueSharpExpressionCompression
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Permutation
import Mathlib.Order.Interval.Finset.Nat

namespace OrderValue
noncomputable section

/-- Revealed-order backward induction for an ordered list of labels. -/
def revealedStage {n : ℕ} (F : Fin n→ℝ→ℝ) : List (Fin n)→ℝ
  | [] => 0
  | i::L => F i (revealedStage F L)

/-- Hidden-order backward induction on a set, with recursion fuel.
At fuel |S| this is the optimal uniformly random-order value for S. -/
def hiddenStage {n : ℕ} (F : Fin n→ℝ→ℝ) : ℕ→Finset (Fin n)→ℝ
  | 0,_ => 0
  | k+1,S => (∑ i∈S,F i (hiddenStage F k (S.erase i)))/(S.card:ℝ)

def hiddenOrder {n : ℕ} (F : Fin n→ℝ→ℝ) : ℝ :=
  hiddenStage F n Finset.univ

def revealedOrder {n : ℕ} (F : Fin n→ℝ→ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin n)).toList.permutations.map (revealedStage F)).sum)/(n.factorial:ℝ)

abbrev OtherLabel {n : ℕ} (i : Fin n) := { j : Fin n // j≠i }

theorem card_otherLabel {n : ℕ} (i : Fin n) : Fintype.card (OtherLabel i)=n-1 := by
  classical
  rw [Fintype.card_subtype_compl]
  simp

/-- All ordered nonempty lists of distinct labels other than i, indexed
by embeddings. This finite set contains every revealed cutoff for i. -/
def revealedPanel {n : ℕ} (F : Fin n→ℝ→ℝ) (i : Fin n) : Finset ℝ := by
  classical
  exact (Finset.Icc 1 (n-1)).biUnion fun r =>
    (Finset.univ : Finset (Fin r ↪ OtherLabel i)).image
      (fun e => revealedStage F (List.ofFn (fun j => (e j).val)))

/-- All hidden cutoffs with at least two remaining labels. Singletons
already occur in the revealed panel, and the empty set is the mean. -/
def hiddenPanel {n : ℕ} (F : Fin n→ℝ→ℝ) (i : Fin n) : Finset ℝ := by
  classical
  exact (((Finset.univ : Finset (Fin n)).erase i).powerset.filter (fun S => 2 ≤ S.card)).image
    (fun S => hiddenStage F S.card S)

def horizonPanel {n : ℕ} (F : Fin n→ℝ→ℝ) (i : Fin n) : Finset ℝ := by
  classical
  exact revealedPanel F i ∪ hiddenPanel F i

/-- The nonterminal revealed cutoff of a label belongs to its panel. -/
theorem revealed_mem_panel {n : ℕ} (F : Fin n→ℝ→ℝ) (i : Fin n)
    (L : List (Fin n)) (hn : L.Nodup) (hi : i∉L) (he : L≠[]) :
    revealedStage F L∈revealedPanel F i := by
  classical
  let e : Fin L.length ↪ OtherLabel i :=
    ⟨fun j => ⟨L.get j,fun h => hi (h ▸ List.get_mem L j)⟩,
      fun a b h => (List.nodup_iff_injective_get.1 hn) (congrArg Subtype.val h)⟩
  have hn' : L.length≤n-1 := by
    have H := Fintype.card_le_of_embedding e
    simpa only [Fintype.card_fin,card_otherLabel] using H
  have hp : 1 ≤ L.length := by
    cases L with
    | nil => exact False.elim (he rfl)
    | cons h t => simp
  unfold revealedPanel
  apply Finset.mem_biUnion.2
  refine ⟨L.length,Finset.mem_Icc.2 ⟨hp,hn'⟩,?_⟩
  apply Finset.mem_image.2
  refine ⟨e,Finset.mem_univ _,?_⟩
  change revealedStage F (List.ofFn (List.get L))=revealedStage F L
  rw [List.ofFn_get]

theorem hidden_mem_panel {n : ℕ} (F : Fin n→ℝ→ℝ) (i : Fin n)
    (S : Finset (Fin n)) (hi : i∉S) (hs : 2 ≤ S.card) :
    hiddenStage F S.card S∈hiddenPanel F i := by
  classical
  unfold hiddenPanel
  apply Finset.mem_image.2
  refine ⟨S,Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_,hs⟩,rfl⟩
  intro j hj
  exact Finset.mem_erase.2 ⟨fun h => hi (h ▸ hj),Finset.mem_univ _⟩

theorem revealed_panel_card {n : ℕ} (F : Fin n→ℝ→ℝ) (i : Fin n) :
    (revealedPanel F i).card≤∑ r∈Finset.Icc 1 (n-1),(n-1).descFactorial r := by
  classical
  unfold revealedPanel
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro r _
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin,card_otherLabel]

theorem hidden_subset_count {α : Type*} [DecidableEq α] (S : Finset α) :
    (S.powerset.filter (fun T => 2 ≤ T.card)).card=2^S.card-(S.card+1) := by
  classical
  let Q := S.powerset.filter (fun T => ¬2 ≤ T.card)
  have E : Q=insert ∅ (S.image fun a => ({a}:Finset α)) := by
    ext T
    simp only [Q,Finset.mem_filter,Finset.mem_powerset,Finset.mem_insert,Finset.mem_image]
    constructor
    · rintro ⟨sub,small⟩
      rcases eq_or_lt_of_le (Nat.zero_le T.card) with h|h
      · exact Or.inl (Finset.card_eq_zero.1 h.symm)
      · have ht : T.card=1 := by omega
        obtain ⟨a,ha⟩ := Finset.card_eq_one.1 ht
        exact Or.inr ⟨a,sub (ha ▸ Finset.mem_singleton_self a),ha.symm⟩
    · rintro (rfl|⟨a,ha,rfl⟩)
      · simp
      · simp [ha]
  have no : (∅ : Finset α)∉ S.image (fun a => ({a}:Finset α)) := by simp
  have C : Q.card=S.card+1 := by
    rw [E,Finset.card_insert_of_notMem no,Finset.card_image_of_injective]
    exact fun a b h => Finset.singleton_inj.1 h
  have total := Finset.filter_card_add_filter_neg_card_eq_card (s:=S.powerset) (p:=fun T => 2 ≤ T.card)
  change (S.powerset.filter (fun T => 2 ≤ T.card)).card+Q.card=S.powerset.card at total
  rw [C,Finset.card_powerset] at total
  omega

theorem hidden_panel_card {n : ℕ} (F : Fin n→ℝ→ℝ) (i : Fin n) :
    (hiddenPanel F i).card≤2^(n-1)-n := by
  classical
  unfold hiddenPanel
  refine Finset.card_image_le.trans ?_
  rw [hidden_subset_count,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  have hn : 0<n := Nat.zero_lt_of_lt i.isLt
  have E : n-1+1=n := by omega
  rw [E]

def horizonPanelBound (n : ℕ) : ℕ :=
  (∑ r∈Finset.Icc 1 (n-1),(n-1).descFactorial r)+(2^(n-1)-n)

theorem horizon_panel_card {n : ℕ} (F : Fin n→ℝ→ℝ) (i : Fin n) :
    (horizonPanel F i).card≤horizonPanelBound n := by
  classical
  unfold horizonPanel horizonPanelBound
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (revealed_panel_card F i) (hidden_panel_card F i))

#print axioms revealed_mem_panel
#print axioms hidden_mem_panel
#print axioms revealed_panel_card
#print axioms hidden_subset_count
#print axioms hidden_panel_card
#print axioms horizon_panel_card
end
end OrderValue
