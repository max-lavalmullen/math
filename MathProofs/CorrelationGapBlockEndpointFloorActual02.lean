import MathProofs.CorrelationGapBlockEndpointFloorActualCore
import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint2
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E2
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
open MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def g:ℚ:=(1/8:ℚ)
theorem gap2: (cert 2).lo=g:=by decide +kernel
theorem gap3: (cert 3).lo=g:=by decide +kernel
theorem support_iff(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+(g:ℝ)):
  sharp (g:ℝ) p ↔ posSupport (weights p)⊆(cert 2).S ∨ posSupport (weights p)⊆(cert 3).S:=by
  have E:=EP2.feasible_supports p pn pm (show (∑x,p x*gridProd x)=((11/24:ℚ):ℝ) by rw [pp];norm_num [g])
  have C2:(cert 2).S.image fullTypes=EP2.S 0:=by decide +kernel
  have C3:(cert 3).S.image fullTypes=EP2.S 3:=by decide +kernel
  rw [←C2,DiameterGrid.support_iff p (cert 2).S, ←C3,DiameterGrid.support_iff p (cert 3).S] at E
  have HH:DiameterProfile.H (g:ℝ)=(1/2:ℝ):=by simpa [g] using DiameterProfile.hE2
  constructor
  · rintro ⟨_,_,_,P⟩
    exact E.mp (by simpa [HH] using P)
  · intro P
    exact ⟨pn,pm,pp,by simpa [HH] using E.mpr P⟩
theorem sufficient2(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)
    (pp:(∑x,p x*gridProd x)=1/3+((cert 2).lo:ℝ))(P:posSupport (weights p)⊆(cert 2).S):sharp ((cert 2).lo:ℝ) p:=by
  rw [gap2] at pp ⊢
  exact (support_iff p pn pm pp).mpr (Or.inl P)
theorem sufficient3(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)
    (pp:(∑x,p x*gridProd x)=1/3+((cert 3).lo:ℝ))(P:posSupport (weights p)⊆(cert 3).S):sharp ((cert 3).lo:ℝ) p:=by
  rw [gap3] at pp ⊢
  exact (support_iff p pn pm pp).mpr (Or.inr P)
#print axioms support_iff
#print axioms sufficient2
#print axioms sufficient3
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E2
