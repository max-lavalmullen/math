import MathProofs.CorrelationGapTwoSureAffineActualRetention
import MathProofs.CorrelationGapTwoSureAffineStrongData
import MathProofs.CorrelationGapTwoSureAffineSpikePositive
namespace MathProofs.TwoSureAffineEnvelope
open Finset
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

theorem uniform_affine_retention (S:Finset ι)(a:ι→ℝ)(A:∀i∈S,0≤a i)(N:0<total a S)
    (u v:ℝ)(u0:0≤u)(uv:u≤v):
    (4000/4173:ℝ)<subsetHidden S a u v/subsetRevealed S a u v:=
  subset_retention_positive strong_rectangle S a A N u v u0 uv

theorem uniform_labelled_order_retention
    (a:ι→ℝ)(u v:ℝ)(u0:0≤u)(uv:u≤v)
    (M:Finset ι→ℝ→ℝ)(H R:Finset ι→ℝ)
    (V:Finset ι→ℝ→ℝ→(ℝ→ℝ)→ℝ)
    (HM:∀S q,((S.card:ℝ)+1)*M S q=max q (total a S)+∑i∈S,(a i+M (S.erase i) q))
    (HV:∀S q c f,((S.card:ℝ)+1)*V S q c f=
      f (c+max q (total a S))+∑i∈S,V (S.erase i) q (c+a i) f)
    (HH:∀S,((S.card:ℝ)+2)*H S=max u (M S v)+max v (M S u)+∑i∈S,(a i+H (S.erase i)))
    (HR:∀S,((S.card:ℝ)+2)*R S=
      V S v 0 (fun x=>max u x)+V S u 0 (fun x=>max v x)+∑i∈S,(a i+R (S.erase i)))
    (S:Finset ι)(A:∀i∈S,0≤a i)(N:0<total a S):
    (4000/4173:ℝ)<H S/R S:=
  labelled_order_retention strong_rectangle a u v u0 uv M H R V HM HV HH HR S A N

#print axioms uniform_affine_retention
#print axioms uniform_labelled_order_retention
#print axioms beats_three_offer_root
#print axioms subset_zero_affine
#print axioms strong_rectangle
#print axioms MathProofs.TwoSureAffineSpike.ordinary_pair_transfer
#print axioms MathProofs.TwoSureAffineSpike.rare_probability_retention
#print axioms MathProofs.TwoSureAffineSpike.known_average_mono
#print axioms MathProofs.TwoSureAffineSpike.ordinary_known_positive
end
end MathProofs.TwoSureAffineEnvelope
