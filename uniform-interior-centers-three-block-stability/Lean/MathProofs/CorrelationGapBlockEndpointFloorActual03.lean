import MathProofs.CorrelationGapBlockEndpointFloorActualCore
import MathProofs.CorrelationGapBlockEndpointUnique03
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E3
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
open MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def g:ℚ:=(1/6:ℚ)
theorem gap4: (cert 4).lo=g:=by decide +kernel
theorem support_iff(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+(g:ℝ)):
  sharp (g:ℝ) p ↔ posSupport (weights p)⊆(cert 4).S:=by
  have H:sharp (g:ℝ) p ↔ EndpointUnique03.sharp p:=by
    have E:DiameterProfile.H (g:ℝ)=(2/3:ℝ):=by simpa [g] using DiameterProfile.hE3
    unfold sharp EndpointUnique03.sharp
    rw [E]
    norm_num [g,EndpointUnique03.g]
  have C:(cert 4).S=EndpointUnique03.U:=by decide +kernel
  rw [H,C]
  constructor
  · intro P
    exact EndpointUnique03.expose _ (fun i=>pn _) ((EndpointUnique03.actual_support p pn pm (by simpa [g,EndpointUnique03.g] using pp)).mp P)
      (DiameterGrid.moments p (EndpointUnique03.g:ℝ) pm (by simpa [g,EndpointUnique03.g] using pp))
  · intro P
    apply (EndpointUnique03.actual_support p pn pm (by simpa [g,EndpointUnique03.g] using pp)).mpr
    exact P.trans (by decide +kernel)
theorem sufficient4(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)
    (pp:(∑x,p x*gridProd x)=1/3+((cert 4).lo:ℝ))(P:posSupport (weights p)⊆(cert 4).S):sharp ((cert 4).lo:ℝ) p:=by
  rw [gap4] at pp ⊢
  exact (support_iff p pn pm pp).mpr (P)
#print axioms support_iff
#print axioms sufficient4
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E3
