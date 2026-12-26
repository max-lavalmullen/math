import MathProofs.CorrelationGapBlockThreeContacts
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
namespace MathProofs.CorrelationGapBlockThreeSharp
open Set
noncomputable section
set_option maxHeartbeats 1500000
abbrev Point:=ℝ×ℝ×ℝ

def pointP (q:Point):ℝ:=P q.1 q.2.1 q.2.2
def cube : Set Point:=Icc (-(1/3):ℝ) (2/3) ×ˢ (Icc (-(1/3):ℝ) (2/3) ×ˢ Icc (-(1/3):ℝ) (2/3))
def nearSet : Set Point:=
    Metric.ball (0,0,0) (1/100) ∪
    Metric.ball (2/3,2/3,2/3) (1/100) ∪
    Metric.ball (11/21,-(1/3),-(1/3)) (1/100) ∪
    Metric.ball (-(1/3),11/21,-(1/3)) (1/100) ∪
    Metric.ball (-(1/3),-(1/3),11/21) (1/100)

theorem compact_cube:IsCompact cube:=by
  unfold cube
  exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem open_near:IsOpen nearSet:=by
  unfold nearSet
  exact ((((Metric.isOpen_ball.union Metric.isOpen_ball).union Metric.isOpen_ball).union Metric.isOpen_ball).union Metric.isOpen_ball)

theorem pointP_continuous:Continuous pointP:=by
  unfold pointP P
  fun_prop

theorem cube_nonneg (q:Point)(hq:q∈cube):0≤pointP q:=by
  rcases hq with ⟨⟨a,b⟩,⟨⟨c,d⟩,⟨e,f⟩⟩⟩
  exact cubic_majorant q.1 q.2.1 q.2.2 a b c d e f

theorem zero_mem_near (q:Point)(hq:q∈cube)(H:pointP q=0):q∈nearSet:=by
  rcases q with ⟨x,y,z⟩
  rcases hq with ⟨⟨a,b⟩,⟨⟨c,d⟩,⟨e,f⟩⟩⟩
  have C:Contacts x y z:=(cubic_zero_contacts x y z a b c d e f).mp H
  rcases C with C|C|C|C|C <;> rcases C with ⟨h1,h2,h3⟩ <;>
    subst_vars <;> simp [nearSet,Metric.mem_ball] <;> norm_num

theorem away_positive:∃δ:ℝ,0<δ ∧ ∀q∈cube \ nearSet,δ≤pointP q:=by
  let K:=cube \ nearSet
  have Kc:IsCompact K:=compact_cube.diff open_near
  by_cases H:K.Nonempty
  · obtain ⟨q,hq,hm⟩:=Kc.exists_isMinOn H pointP_continuous.continuousOn
    have N:0≤pointP q:=cube_nonneg q hq.1
    have Pp:0<pointP q:=by
      by_contra C
      have E:pointP q=0:=by linarith
      exact hq.2 (zero_mem_near q hq.1 E)
    exact ⟨pointP q,Pp,fun z hz=>hm hz⟩
  · refine ⟨1,by norm_num,?_⟩
    intro q hq
    exact False.elim (H ⟨q,hq⟩)

#print axioms away_positive
end
end MathProofs.CorrelationGapBlockThreeSharp
