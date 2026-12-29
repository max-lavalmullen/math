import MathProofs.CorrelationGapBlockEndpointFloorActualCore
import MathProofs.CorrelationGapBlockEndpointUnique05
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E5
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
open MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def g:ℚ:=(7/15:ℚ)
theorem gap6: (cert 6).lo=g:=by decide +kernel
theorem support_iff(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+(g:ℝ)):
  sharp (g:ℝ) p ↔ posSupport (weights p)⊆(cert 6).S:=by
  have H:sharp (g:ℝ) p ↔ EndpointUnique05.sharp p:=by
    have E:DiameterProfile.H (g:ℝ)=(1:ℝ):=by simpa [g] using DiameterProfile.hE5
    unfold sharp EndpointUnique05.sharp
    rw [E]
    norm_num [g,EndpointUnique05.g]
  have C:(cert 6).S=EndpointUnique05.U:=by decide +kernel
  rw [H,C]
  constructor
  · intro P
    exact EndpointUnique05.expose _ (fun i=>pn _) ((EndpointUnique05.actual_support p pn pm (by simpa [g,EndpointUnique05.g] using pp)).mp P)
      (DiameterGrid.moments p (EndpointUnique05.g:ℝ) pm (by simpa [g,EndpointUnique05.g] using pp))
  · intro P
    apply (EndpointUnique05.actual_support p pn pm (by simpa [g,EndpointUnique05.g] using pp)).mpr
    exact P.trans (by decide +kernel)
theorem sufficient6(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)
    (pp:(∑x,p x*gridProd x)=1/3+((cert 6).lo:ℝ))(P:posSupport (weights p)⊆(cert 6).S):sharp ((cert 6).lo:ℝ) p:=by
  rw [gap6] at pp ⊢
  exact (support_iff p pn pm pp).mpr (P)
#print axioms support_iff
#print axioms sufficient6
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E5
