import MathProofs.CorrelationGapTwoSureAffineTaggedFinite
import MathProofs.CorrelationGapTwoSureAffineValues
namespace MathProofs.TwoSureAffineEnvelope
open Finset MathProofs.TwoSureAffineSpike
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

theorem actual_affine_retention (B:BoxBound ⟨0,1,0,3/2⟩)
    (S:Finset ι)(a:ι→ℝ)(q:Bool→ℝ)(A:∀i∈S,0 ≤ a i)
    (u0:0 ≤ q false)(uv:q false ≤ q true)
    (N:0 < total a S):
    (4000/4173:ℝ) < hiddenValue (taggedRef a q) (twoSet S)/
      knownValue (taggedRef a q) (twoSet S) id:=by
  rw [two_hidden_value a q _ (hiddenValue_empty _) (hiddenValue_rec _),
      two_known_tag_value a q _ (knownValue_rec _).1 (knownValue_rec _).2]
  exact subset_retention_positive B S a A N _ _ u0 uv

theorem actual_finite_bound (B:BoxBound ⟨0,1,0,3/2⟩)
    (a p:ι→ℝ)(q:Bool→ℝ)(A:∀i,0 ≤ a i)(P0:∀i,0 < p i)(P1:∀i,p i ≤ 1)
    (u0:0 ≤ q false)(uv:q false ≤ q true)
    (S:Finset ι)(N:0 < total a S):
    let G:=approxStage tagAffine (tagA a) (tagP p) (tagQ q)
    (4000/4173:ℝ)-total p S+
      total (fun i=>a i*p i) S/(2*knownValue (taggedRef a q) (twoSet S) id) <
      hiddenValue G (twoSet S)/knownValue G (twoSet S) id:=by
  dsimp
  exact tagged_finite_bound B a p q A P0 P1 u0 uv
    (hiddenValue (taggedRef a q)) (hiddenValue _)
    (hiddenValue_empty _) (hiddenValue_empty _) (hiddenValue_rec _) (hiddenValue_rec _)
    (knownValue (taggedRef a q)) (knownValue _) (knownValue_rec _) (knownValue_rec _) S N

theorem actual_finite_rare_retention (B:BoxBound ⟨0,1,0,3/2⟩)
    (a p:ι→ℝ)(q:Bool→ℝ)(A:∀i,0 ≤ a i)(P0:∀i,0 < p i)(P1:∀i,p i ≤ 1)
    (u0:0 ≤ q false)(uv:q false ≤ q true)
    (S:Finset ι)(N:0 < total a S)(E:total p S ≤ 1/1200):
    let G:=approxStage tagAffine (tagA a) (tagP p) (tagQ q)
    (267+4*Real.sqrt 102)/321 < hiddenValue G (twoSet S)/knownValue G (twoSet S) id:=by
  dsimp
  exact tagged_rare_retention B a p q A P0 P1 u0 uv
    (hiddenValue (taggedRef a q)) (hiddenValue _)
    (hiddenValue_empty _) (hiddenValue_empty _) (hiddenValue_rec _) (hiddenValue_rec _)
    (knownValue (taggedRef a q)) (knownValue _) (knownValue_rec _) (knownValue_rec _) S N E

#print axioms actual_affine_retention
#print axioms actual_finite_bound
#print axioms actual_finite_rare_retention
end
end MathProofs.TwoSureAffineEnvelope
