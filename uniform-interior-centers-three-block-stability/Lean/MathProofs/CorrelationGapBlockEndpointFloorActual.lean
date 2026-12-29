import MathProofs.CorrelationGapBlockEndpointFloorActual00
import MathProofs.CorrelationGapBlockEndpointFloorActual01
import MathProofs.CorrelationGapBlockEndpointFloorActual02
import MathProofs.CorrelationGapBlockEndpointFloorActual03
import MathProofs.CorrelationGapBlockEndpointFloorActual04
import MathProofs.CorrelationGapBlockEndpointFloorActual05
import MathProofs.CorrelationGapBlockEndpointFloorActual06
import MathProofs.CorrelationGapBlockEndpointFloorActual07
import MathProofs.CorrelationGapBlockEndpointFloorActual08
import MathProofs.CorrelationGapBlockEndpointFloorActual09
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints
open Finset MathProofs.FiniteMomentCompression MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0

theorem all_sufficient(k:Fin 11)(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)
    (pp:(∑x,p x*gridProd x)=1/3+((cert k).lo:ℝ))(P:posSupport (weights p)⊆(cert k).S):sharp ((cert k).lo:ℝ) p:=by
  fin_cases k
  · exact E0.sufficient0 p pn pm pp P
  · exact E1.sufficient1 p pn pm pp P
  · exact E2.sufficient2 p pn pm pp P
  · exact E2.sufficient3 p pn pm pp P
  · exact E3.sufficient4 p pn pm pp P
  · exact E4.sufficient5 p pn pm pp P
  · exact E5.sufficient6 p pn pm pp P
  · exact E6.sufficient7 p pn pm pp P
  · exact E7.sufficient8 p pn pm pp P
  · exact E8.sufficient9 p pn pm pp P
  · exact E9.sufficient10 p pn pm pp P

theorem all_actual(k:Fin 11):
    ∃P:Law (Ground 3 3),IsPI P (fun _=>1/3) ∧ sharp ((cert k).lo:ℝ) (gridProb P) ∧
      posSupport (weights (gridProb P))=(cert k).S ∧
      (∀i ∈ (cert k).S,radius (cert k) ((cert k).lo:ℝ) ≤ weights (gridProb P) i) ∧
      ∀p:SortedGrid 3 → ℝ,sharp ((cert k).lo:ℝ) p → posSupport (weights p)⊆(cert k).S →
        (∀r:ℝ,(∀i ∈ (cert k).S,r ≤ weights p i) → r ≤ radius (cert k) ((cert k).lo:ℝ)) ∧
        ((∀i ∈ (cert k).S,radius (cert k) ((cert k).lo:ℝ) ≤ weights p i) → weights p=weights (gridProb P)):=
  point_actual k (all_sufficient k)

theorem radius_max(k:Fin 11):radius (cert k) ((cert k).lo:ℝ) ≤ 1/4:=by
  have E:radius (cert k) ((cert k).lo:ℝ)=
      (((cert k).m*(cert k).lo+(cert k).b:ℚ):ℝ):=by
    unfold radius
    rw [Rat.cast_add,Rat.cast_mul]
  have Q:((1/4:ℚ):ℝ)=(1/4:ℝ):=by norm_num
  rw [E,←Q,Rat.cast_le]
  exact all_radius_max k

theorem radius_eq_max(k:Fin 11):(radius (cert k) ((cert k).lo:ℝ)=1/4) ↔ k=4:=by
  have E:radius (cert k) ((cert k).lo:ℝ)=
      (((cert k).m*(cert k).lo+(cert k).b:ℚ):ℝ):=by
    unfold radius
    rw [Rat.cast_add,Rat.cast_mul]
  have Q:((1/4:ℚ):ℝ)=(1/4:ℝ):=by norm_num
  rw [E,←Q,Rat.cast_inj]
  exact radius_max_iff k
#print axioms all_actual
#print axioms radius_max
#print axioms radius_eq_max
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints
