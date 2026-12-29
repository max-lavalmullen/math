import MathProofs.CorrelationGapBlockEndpointFloorActualCore
import MathProofs.CorrelationGapBlockEndpointUnique06
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E6
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
open MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def g:ℚ:=(202/177:ℚ)
theorem gap7: (cert 7).lo=g:=by decide +kernel
theorem support_iff(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+(g:ℝ)):
  sharp (g:ℝ) p ↔ posSupport (weights p)⊆(cert 7).S:=by
  have H:sharp (g:ℝ) p ↔ EndpointUnique06.sharp p:=by
    have E:DiameterProfile.H (g:ℝ)=(1:ℝ):=by simpa [g] using DiameterProfile.hE6
    unfold sharp EndpointUnique06.sharp
    rw [E]
    norm_num [g,EndpointUnique06.g]
  have C:(cert 7).S=EndpointUnique06.U:=by decide +kernel
  rw [H,C]
  constructor
  · intro P
    exact EndpointUnique06.expose _ (fun i=>pn _) ((EndpointUnique06.actual_support p pn pm (by simpa [g,EndpointUnique06.g] using pp)).mp P)
      (DiameterGrid.moments p (EndpointUnique06.g:ℝ) pm (by simpa [g,EndpointUnique06.g] using pp))
  · intro P
    apply (EndpointUnique06.actual_support p pn pm (by simpa [g,EndpointUnique06.g] using pp)).mpr
    exact P.trans (by decide +kernel)
theorem sufficient7(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)
    (pp:(∑x,p x*gridProd x)=1/3+((cert 7).lo:ℝ))(P:posSupport (weights p)⊆(cert 7).S):sharp ((cert 7).lo:ℝ) p:=by
  rw [gap7] at pp ⊢
  exact (support_iff p pn pm pp).mpr (P)
#print axioms support_iff
#print axioms sufficient7
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E6
