import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Sequences
namespace OrderValue
open Set Filter Topology
noncomputable section

/-- All finitely many bounded coordinates can be extracted together. -/
theorem finite_coordinate_subseq {ι:Type*}[Fintype ι](v:ℕ→ι→ℝ)(B:ℝ)
    (h:∀ k i,|v k i|≤B):
    ∃ (l:ι→ℝ)(φ:ℕ→ℕ),StrictMono φ ∧ Tendsto (fun k=>v (φ k)) atTop (𝓝 l) ∧
       (∀ i,Tendsto (fun k=>v (φ k) i) atTop (𝓝 (l i))) ∧ (∀ i,|l i|≤B):=by
  let S:Set (ι→ℝ):=Icc (fun _=> -B) (fun _=>B)
  have hc:IsCompact S:=isCompact_Icc
  have H:∀ k,v k∈S:=by
    intro k
    exact ⟨fun i=>(abs_le.mp (h k i)).1,fun i=>(abs_le.mp (h k i)).2⟩
  obtain ⟨l,hl,φ,hm,ht⟩:=hc.tendsto_subseq H
  refine ⟨l,φ,hm,ht,?_,?_⟩
  · intro i
    exact (continuous_apply i).continuousAt.tendsto.comp ht
  · intro i
    exact abs_le.mpr ⟨hl.1 i,hl.2 i⟩

#print axioms finite_coordinate_subseq
end
end OrderValue
