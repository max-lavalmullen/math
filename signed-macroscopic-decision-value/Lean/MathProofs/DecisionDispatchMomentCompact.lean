import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Instances.Real.Lemmas
namespace DecisionDispatch
open Finset
open scoped BigOperators
noncomputable section
variable {I C:Type} [Fintype I] [Fintype C]
/-- General finite moment class, with nonnegative normalized weights and
an arbitrary finite list of linear equality constraints. -/
def finiteMomentSet (a:I→C→ℝ) (b:C→ℝ):Set (I→ℝ):=
  {p | (∀ i,0≤p i) ∧ (∑ i,p i=1) ∧ ∀ c,∑ i,p i*a i c=b c}
theorem finite_moment_closed (a:I→C→ℝ) (b:C→ℝ):IsClosed (finiteMomentSet a b) := by
  have E:finiteMomentSet a b =
      ((⋂ i:I,{p:I→ℝ | 0≤p i}) ∩ {p:I→ℝ | ∑ i,p i=1}) ∩
      (⋂ c:C,{p:I→ℝ | ∑ i,p i*a i c=b c}) := by
    ext p
    simp [finiteMomentSet,and_assoc]
  rw [E]
  apply IsClosed.inter
  · apply IsClosed.inter
    · apply isClosed_iInter
      intro i
      exact isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finset_sum _ fun i _=>continuous_apply i) continuous_const
  · apply isClosed_iInter
    intro c
    exact isClosed_eq (continuous_finset_sum _ fun i _=>(continuous_apply i).mul continuous_const) continuous_const
theorem finite_moment_compact (a:I→C→ℝ) (b:C→ℝ):IsCompact (finiteMomentSet a b) := by
  have K:IsCompact {p:I→ℝ | ∀ i:I,p i∈Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite fun _=>isCompact_Icc
  apply K.of_isClosed_subset (finite_moment_closed a b)
  intro p hp
  obtain ⟨hn,hs,_⟩:=hp
  intro i
  refine ⟨hn i,?_⟩
  calc
    p i≤∑ j,p j:=single_le_sum (fun j _=>hn j) (mem_univ i)
    _=1:=hs
theorem finite_moment_max (a:I→C→ℝ) (b:C→ℝ) (f:I→ℝ)
    (h:(finiteMomentSet a b).Nonempty):
    ∃ p∈finiteMomentSet a b,∀ q∈finiteMomentSet a b,(∑ i,q i*f i)≤∑ i,p i*f i := by
  have ct:Continuous (fun p:I→ℝ=>∑ i,p i*f i):=
    continuous_finset_sum _ fun i _=>(continuous_apply i).mul continuous_const
  obtain ⟨p,hp,M⟩:=(finite_moment_compact a b).exists_isMaxOn h ct.continuousOn
  exact ⟨p,hp,fun q hq=>M hq⟩
#print axioms finite_moment_closed
#print axioms finite_moment_compact
#print axioms finite_moment_max
end
end DecisionDispatch
