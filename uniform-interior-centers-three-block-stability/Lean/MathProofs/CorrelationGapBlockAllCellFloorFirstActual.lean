import MathProofs.CorrelationGapBlockAllCellFloorFirstFace
import MathProofs.CorrelationGapBlockAllCellFloorActual
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.AllCells.FirstFace
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
open MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0

theorem support_eq:c00.S=cellS 0:=by decide +kernel
theorem actual_iff(g:ℝ)(gl:0<g)(gh:g ≤ 1/33)(p:SortedGrid 3 → ℝ)(HP:sharp g p):
    (∀i ∈ c00.S,3*g ≤ weights p i) ↔
      ∃t:ℝ,3*g ≤ t ∧ t ≤ 1/6-5*g/2 ∧ weights p=law g t:=by
  have ps:posSupport (weights p)⊆c00.S:=by
    rw [support_eq]
    exact (support0 g (by push_cast;linarith) (by push_cast;linarith) p HP.1 HP.2.1 HP.2.2.1).mp HP
  exact optimal_iff g gl.le gh _ (support_zero (fun i=>HP.1 _) ps)
    (DiameterGrid.moments p g HP.2.1 HP.2.2.1)

theorem realize_every(g t:ℝ)(gl:0<g)(gh:g ≤ 1/33)(tl:3*g ≤ t)(th:t ≤ 1/6-5*g/2):
    ∃P:Law (Ground 3 3),IsPI P (fun _=>1/3) ∧ sharp g (gridProb P) ∧
      weights (gridProb P)=law g t ∧ ∀i ∈ c00.S,3*g ≤ weights (gridProb P) i:=by
  let w:=law g t
  have pm:=law_mom g t
  have po:=law_off g t
  have F:∀i ∈ c00.S,3*g ≤ w i:=(optimal_iff g gl.le gh w po pm).mpr ⟨t,tl,th,rfl⟩
  have pn:∀i,0 ≤ w i:=by
    intro i
    by_cases M:i ∈ c00.S
    · linarith [F i M]
    · change 0 ≤ law g t i
      rw [po i M]
  have ps:posSupport w⊆cellS 0:=by
    rw [←support_eq]
    intro i hi
    by_contra K
    rw [mem_posSupport] at hi
    change 0 < law g t i at hi
    rw [po i K] at hi
    exact (lt_irrefl 0) hi
  obtain ⟨GM,PP⟩:=from_moments w g pm
  have PN:∀x,0 ≤ fromWeights w x:=fun x=>pn _
  have K:sharp g (fromWeights w):=by
    apply (support0 g (by push_cast;linarith) (by push_cast;linarith) _ PN GM PP).mpr
    change posSupport (weights (fromWeights w))⊆cellS 0
    rwa [weight_roundtrip]
  obtain ⟨P,hP,E⟩:=gridMoments_realize (by decide) _ PN GM
  have W:weights (gridProb P)=w:=by rw [E,weight_roundtrip]
  exact ⟨P,hP,by rwa [E],W,by rw [W];exact F⟩
#print axioms actual_iff
#print axioms realize_every
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.AllCells.FirstFace
