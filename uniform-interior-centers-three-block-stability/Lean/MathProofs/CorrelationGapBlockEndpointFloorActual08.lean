import MathProofs.CorrelationGapBlockEndpointFloorActualCore
import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint8
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E8
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
open MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def g:ℚ:=(37/26:ℚ)
theorem gap9: (cert 9).lo=g:=by decide +kernel
theorem support_iff(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+(g:ℝ)):
  sharp (g:ℝ) p ↔ posSupport (weights p)⊆(cert 9).S:=by
  have E:=EP8.feasible_supports p pn pm (show (∑x,p x*gridProd x)=((137/78:ℚ):ℝ) by rw [pp];norm_num [g])
  have C9:(cert 9).S.image fullTypes=EP8.S 0:=by decide +kernel
  rw [←C9,DiameterGrid.support_iff p (cert 9).S] at E
  have HH:DiameterProfile.H (g:ℝ)=(2/3:ℝ):=by simpa [g] using DiameterProfile.hE8
  constructor
  · rintro ⟨_,_,_,P⟩
    exact E.mp (by simpa [HH] using P)
  · intro P
    exact ⟨pn,pm,pp,by simpa [HH] using E.mpr P⟩
theorem sufficient9(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)
    (pp:(∑x,p x*gridProd x)=1/3+((cert 9).lo:ℝ))(P:posSupport (weights p)⊆(cert 9).S):sharp ((cert 9).lo:ℝ) p:=by
  rw [gap9] at pp ⊢
  exact (support_iff p pn pm pp).mpr (P)
#print axioms support_iff
#print axioms sufficient9
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E8
