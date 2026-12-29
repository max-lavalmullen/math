import MathProofs.CorrelationGapBlockEndpointFloorData
import MathProofs.CorrelationGapBlockMinimumThreeDiameterProfileData
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
open MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def sharp(g:ℝ)(p:SortedGrid 3 → ℝ):Prop:=(∀x,0 ≤ p x) ∧ GridMoments p ∧ (∑x,p x*gridProd x)=1/3+g ∧
  ∀v:ℝ,0 ≤ v → v ≤ 1/6 → DiameterProfile.H g ≤ tvDistance p (massN pt (weight v))

theorem point_actual(k:Fin 11)
    (sufficient:∀p:SortedGrid 3 → ℝ,(∀x,0 ≤ p x) → GridMoments p →
      (∑x,p x*gridProd x)=1/3+((cert k).lo:ℝ) → posSupport (weights p)⊆(cert k).S → sharp ((cert k).lo:ℝ) p):
    ∃P:Law (Ground 3 3),IsPI P (fun _=>1/3) ∧ sharp ((cert k).lo:ℝ) (gridProb P) ∧
      posSupport (weights (gridProb P))=(cert k).S ∧
      (∀i ∈ (cert k).S,radius (cert k) ((cert k).lo:ℝ) ≤ weights (gridProb P) i) ∧
      ∀p:SortedGrid 3 → ℝ,sharp ((cert k).lo:ℝ) p → posSupport (weights p)⊆(cert k).S →
        (∀r:ℝ,(∀i ∈ (cert k).S,r ≤ weights p i) → r ≤ radius (cert k) ((cert k).lo:ℝ)) ∧
        ((∀i ∈ (cert k).S,radius (cert k) ((cert k).lo:ℝ) ≤ weights p i) → weights p=weights (gridProb P)):=by
  let c:=cert k
  let w:Fin 20 → ℝ:=fun i=>(q k i:ℝ)
  let g:ℚ:=c.lo
  have W:=all_point k
  have pn:∀i,0 ≤ w i:=point_nn c g (q k) W
  have pm:=point_moments c g (q k) W
  have F:∀i ∈ c.S,radius c (g:ℝ) ≤ w i:=point_floor c g (q k) W
  have O:∀i,i ∉ c.S → w i=0:=point_off c g (q k) W
  have rp:0<radius c (g:ℝ):=by
    unfold radius
    exact_mod_cast all_radius_pos k
  have SS:posSupport w=c.S:=by
    ext i
    rw [mem_posSupport]
    constructor
    · intro H
      by_contra K
      rw [O i K] at H
      exact (lt_irrefl 0) H
    · intro H
      exact rp.trans_le (F i H)
  obtain ⟨GM,PP⟩:=from_moments w (g:ℝ) pm
  have PN:∀x,0 ≤ fromWeights w x:=fun x=>pn _
  have K:sharp (g:ℝ) (fromWeights w):=sufficient _ PN GM PP (by rw [weight_roundtrip,SS])
  obtain ⟨P,hP,E⟩:=gridMoments_realize (by decide) _ PN GM
  have X:weights (gridProb P)=w:=by rw [E,weight_roundtrip]
  refine ⟨P,hP,by rwa [E],by rw [X,SS],by rw [X];exact F,?_⟩
  intro p hp ps
  have M:=DiameterGrid.moments p (g:ℝ) hp.2.1 hp.2.2.1
  have off:=support_zero (fun i=>hp.1 _) ps
  constructor
  · intro r hr
    exact upper c (all_dual k) (g:ℝ) r _ off M hr
  · intro hr
    rw [X]
    exact point_unique c g (q k) (all_dual k) W (all_rank k) _ off M hr
#print axioms point_actual
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints
