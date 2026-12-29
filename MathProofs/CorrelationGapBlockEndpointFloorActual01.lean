import MathProofs.CorrelationGapBlockEndpointFloorActualCore
import MathProofs.CorrelationGapBlockEndpointUnique01
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E1
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
open MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def g:ℚ:=(1/9:ℚ)
theorem gap1: (cert 1).lo=g:=by decide +kernel
theorem support_iff(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+(g:ℝ)):
  sharp (g:ℝ) p ↔ posSupport (weights p)⊆(cert 1).S:=by
  have H:sharp (g:ℝ) p ↔ EndpointUnique01.sharp p:=by
    have E:DiameterProfile.H (g:ℝ)=(1/2:ℝ):=by simpa [g] using DiameterProfile.hE1
    unfold sharp EndpointUnique01.sharp
    rw [E]
    norm_num [g,EndpointUnique01.g]
  have C:(cert 1).S=EndpointUnique01.U:=by decide +kernel
  rw [H,C]
  constructor
  · intro P
    exact EndpointUnique01.expose _ (fun i=>pn _) ((EndpointUnique01.actual_support p pn pm (by simpa [g,EndpointUnique01.g] using pp)).mp P)
      (DiameterGrid.moments p (EndpointUnique01.g:ℝ) pm (by simpa [g,EndpointUnique01.g] using pp))
  · intro P
    apply (EndpointUnique01.actual_support p pn pm (by simpa [g,EndpointUnique01.g] using pp)).mpr
    exact P.trans (by decide +kernel)
theorem sufficient1(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)
    (pp:(∑x,p x*gridProd x)=1/3+((cert 1).lo:ℝ))(P:posSupport (weights p)⊆(cert 1).S):sharp ((cert 1).lo:ℝ) p:=by
  rw [gap1] at pp ⊢
  exact (support_iff p pn pm pp).mpr (P)
#print axioms support_iff
#print axioms sufficient1
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E1
