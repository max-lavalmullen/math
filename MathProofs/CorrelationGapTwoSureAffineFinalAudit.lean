import MathProofs.CorrelationGapTwoSureAffineUniformAudit
import MathProofs.CorrelationGapTwoSureAffineActualFinite
namespace MathProofs.TwoSureAffineEnvelope
open Finset MathProofs.TwoSureAffineSpike
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

theorem uniform_actual_affine_retention
    (S:Finset ι)(a:ι→ℝ)(q:Bool→ℝ)(A:∀i∈S,0 ≤ a i)
    (u0:0 ≤ q false)(uv:q false ≤ q true)(N:0 < total a S):
    (4000/4173:ℝ) < hiddenValue (taggedRef a q) (twoSet S)/
      knownValue (taggedRef a q) (twoSet S) id:=
  actual_affine_retention strong_rectangle S a q A u0 uv N

theorem uniform_actual_finite_bound
    (a p:ι→ℝ)(q:Bool→ℝ)(A:∀i,0 ≤ a i)(P0:∀i,0 < p i)(P1:∀i,p i ≤ 1)
    (u0:0 ≤ q false)(uv:q false ≤ q true)
    (S:Finset ι)(N:0 < total a S):
    let G:=approxStage tagAffine (tagA a) (tagP p) (tagQ q)
    (4000/4173:ℝ)-total p S+
      total (fun i=>a i*p i) S/(2*knownValue (taggedRef a q) (twoSet S) id) <
      hiddenValue G (twoSet S)/knownValue G (twoSet S) id:=
  actual_finite_bound strong_rectangle a p q A P0 P1 u0 uv S N

theorem uniform_actual_rare_retention
    (a p:ι→ℝ)(q:Bool→ℝ)(A:∀i,0 ≤ a i)(P0:∀i,0 < p i)(P1:∀i,p i ≤ 1)
    (u0:0 ≤ q false)(uv:q false ≤ q true)
    (S:Finset ι)(N:0 < total a S)(E:total p S ≤ 1/1200):
    let G:=approxStage tagAffine (tagA a) (tagP p) (tagQ q)
    (267+4*Real.sqrt 102)/321 < hiddenValue G (twoSet S)/knownValue G (twoSet S) id:=
  actual_finite_rare_retention strong_rectangle a p q A P0 P1 u0 uv S N E

#print axioms uniform_actual_affine_retention
#print axioms uniform_actual_finite_bound
#print axioms uniform_actual_rare_retention
#print axioms uniform_affine_retention
#print axioms uniform_labelled_order_retention
#print axioms strong_rectangle
#print axioms beats_three_offer_root
#print axioms subset_zero_affine
#print axioms MathProofs.TwoSureAffineSpike.hiddenValue_rec
#print axioms MathProofs.TwoSureAffineSpike.knownValue_rec
#print axioms MathProofs.TwoSureAffineSpike.spike_error
#print axioms MathProofs.TwoSureAffineSpike.hidden_pair_perturbation
#print axioms MathProofs.TwoSureAffineSpike.finite_rec_pair_retention
#print axioms MathProofs.TwoSureAffineSpike.rare_probability_retention
end
end MathProofs.TwoSureAffineEnvelope
