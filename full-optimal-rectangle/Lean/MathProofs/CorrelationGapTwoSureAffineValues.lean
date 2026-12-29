import MathProofs.CorrelationGapTwoSureAffineKnownRecursion
namespace MathProofs.TwoSureAffineSpike
open Finset
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

/-- Bellman continuation value under a uniformly selected next label. -/
def hiddenValue (F:Stages ι)(S:Finset ι):ℝ:=
  if S=∅ then 0 else
    (∑ i∈S.attach,F i.val (hiddenValue F (S.erase i.val)))/(S.card:ℝ)
termination_by S.card
decreasing_by exact card_erase_lt_of_mem i.property

/-- Revealed-order expectation obtained by averaging over the first label,
and then recursively averaging the remaining orders. -/
def knownValue (F:Stages ι)(S:Finset ι)(f:ℝ→ℝ):ℝ:=
  if S=∅ then f 0 else
    (∑ i∈S.attach,knownValue F (S.erase i.val) (fun x=>f (F i.val x)))/(S.card:ℝ)
termination_by S.card
decreasing_by exact card_erase_lt_of_mem i.property

theorem hiddenValue_empty (F:Stages ι):hiddenValue F ∅=0:=by
  rw [hiddenValue]
  simp
theorem hiddenValue_rec (F:Stages ι)(S:Finset ι):
    (S.card:ℝ)*hiddenValue F S=∑i∈S,F i (hiddenValue F (S.erase i)):=by
  by_cases E:S=∅
  · subst S;simp [hiddenValue_empty]
  · have C:(0:ℝ)<S.card:=by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr E)
    conv_lhs => rw [hiddenValue,if_neg E]
    rw [Finset.sum_attach S (fun i=>F i (hiddenValue F (S.erase i)))]
    field_simp [ne_of_gt C] <;> ring

theorem knownValue_rec (F:Stages ι):KnownRec F (knownValue F):=by
  constructor
  · intro f;rw [knownValue];simp
  · intro S f
    by_cases E:S=∅
    · subst S;simp
    · have C:(0:ℝ)<S.card:=by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr E)
      conv_lhs => rw [knownValue,if_neg E]
      rw [Finset.sum_attach S (fun i=>knownValue F (S.erase i) (fun x=>f (F i x)))]
      field_simp [ne_of_gt C] <;> ring

#print axioms hiddenValue_empty
#print axioms hiddenValue_rec
#print axioms knownValue_rec
end
end MathProofs.TwoSureAffineSpike
