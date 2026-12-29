import MathProofs.CorrelationGapBlockEndpointFloorActualCore
import MathProofs.CorrelationGapBlockEndpointUnique09
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E9
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
open MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def g:ℚ:=(32/21:ℚ)
theorem gap10: (cert 10).lo=g:=by decide +kernel
theorem support_iff(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+(g:ℝ)):
  sharp (g:ℝ) p ↔ posSupport (weights p)⊆(cert 10).S:=by
  have H:sharp (g:ℝ) p ↔ EndpointUnique09.sharp p:=by
    have E:DiameterProfile.H (g:ℝ)=(2/3:ℝ):=by simpa [g] using DiameterProfile.hE9
    unfold sharp EndpointUnique09.sharp
    rw [E]
    norm_num [g,EndpointUnique09.g]
  have C:(cert 10).S=EndpointUnique09.U:=by decide +kernel
  rw [H,C]
  constructor
  · intro P
    exact EndpointUnique09.expose _ (fun i=>pn _) ((EndpointUnique09.actual_support p pn pm (by simpa [g,EndpointUnique09.g] using pp)).mp P)
      (DiameterGrid.moments p (EndpointUnique09.g:ℝ) pm (by simpa [g,EndpointUnique09.g] using pp))
  · intro P
    apply (EndpointUnique09.actual_support p pn pm (by simpa [g,EndpointUnique09.g] using pp)).mpr
    exact P.trans (by decide +kernel)
theorem sufficient10(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)
    (pp:(∑x,p x*gridProd x)=1/3+((cert 10).lo:ℝ))(P:posSupport (weights p)⊆(cert 10).S):sharp ((cert 10).lo:ℝ) p:=by
  rw [gap10] at pp ⊢
  exact (support_iff p pn pm pp).mpr (P)
#print axioms support_iff
#print axioms sufficient10
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E9
