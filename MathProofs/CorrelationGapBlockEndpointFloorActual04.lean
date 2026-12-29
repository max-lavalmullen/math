import MathProofs.CorrelationGapBlockEndpointFloorActualCore
import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint4
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E4
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
open MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def g:ℚ:=(4/15:ℚ)
theorem gap5: (cert 5).lo=g:=by decide +kernel
theorem support_iff(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+(g:ℝ)):
  sharp (g:ℝ) p ↔ posSupport (weights p)⊆(cert 5).S:=by
  have E:=EP4.feasible_supports p pn pm (show (∑x,p x*gridProd x)=((3/5:ℚ):ℝ) by rw [pp];norm_num [g])
  have C5:(cert 5).S.image fullTypes=EP4.S 0:=by decide +kernel
  rw [←C5,DiameterGrid.support_iff p (cert 5).S] at E
  have HH:DiameterProfile.H (g:ℝ)=(2/3:ℝ):=by simpa [g] using DiameterProfile.hE4
  constructor
  · rintro ⟨_,_,_,P⟩
    exact E.mp (by simpa [HH] using P)
  · intro P
    exact ⟨pn,pm,pp,by simpa [HH] using E.mpr P⟩
theorem sufficient5(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)
    (pp:(∑x,p x*gridProd x)=1/3+((cert 5).lo:ℝ))(P:posSupport (weights p)⊆(cert 5).S):sharp ((cert 5).lo:ℝ) p:=by
  rw [gap5] at pp ⊢
  exact (support_iff p pn pm pp).mpr (P)
#print axioms support_iff
#print axioms sufficient5
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E4
