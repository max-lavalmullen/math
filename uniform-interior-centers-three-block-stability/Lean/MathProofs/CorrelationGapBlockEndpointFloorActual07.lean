import MathProofs.CorrelationGapBlockEndpointFloorActualCore
import MathProofs.CorrelationGapBlockEndpointUnique07
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E7
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
open MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def g:ℚ:=(38/27:ℚ)
theorem gap8: (cert 8).lo=g:=by decide +kernel
theorem support_iff(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+(g:ℝ)):
  sharp (g:ℝ) p ↔ posSupport (weights p)⊆(cert 8).S:=by
  have H:sharp (g:ℝ) p ↔ EndpointUnique07.sharp p:=by
    have E:DiameterProfile.H (g:ℝ)=(19/27:ℝ):=by simpa [g] using DiameterProfile.hE7
    unfold sharp EndpointUnique07.sharp
    rw [E]
    norm_num [g,EndpointUnique07.g]
  have C:(cert 8).S=EndpointUnique07.U:=by decide +kernel
  rw [H,C]
  constructor
  · intro P
    exact EndpointUnique07.expose _ (fun i=>pn _) ((EndpointUnique07.actual_support p pn pm (by simpa [g,EndpointUnique07.g] using pp)).mp P)
      (DiameterGrid.moments p (EndpointUnique07.g:ℝ) pm (by simpa [g,EndpointUnique07.g] using pp))
  · intro P
    apply (EndpointUnique07.actual_support p pn pm (by simpa [g,EndpointUnique07.g] using pp)).mpr
    exact P.trans (by decide +kernel)
theorem sufficient8(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)
    (pp:(∑x,p x*gridProd x)=1/3+((cert 8).lo:ℝ))(P:posSupport (weights p)⊆(cert 8).S):sharp ((cert 8).lo:ℝ) p:=by
  rw [gap8] at pp ⊢
  exact (support_iff p pn pm pp).mpr (P)
#print axioms support_iff
#print axioms sufficient8
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E7
