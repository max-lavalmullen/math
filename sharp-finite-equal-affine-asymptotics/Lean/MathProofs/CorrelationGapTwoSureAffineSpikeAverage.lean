import MathProofs.CorrelationGapTwoSureAffineSpikeBridge
namespace MathProofs.TwoSureAffineSpike
open Finset
noncomputable section
set_option maxHeartbeats 0
variable {ι κ:Type*} [DecidableEq ι]

theorem known_average_mono (F G:Stages ι)(a e:ι→ℝ)(v:ℝ)(v0:0≤v)
    (P:StagePair F G a e v)(T:Finset κ)(w:κ→ℝ)(order:κ→List ι)
    (W:∀k∈T,0≤w k):
    (∑k∈T,w k*compose G (order k))≤∑k∈T,w k*compose F (order k):=by
  apply sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_left (known_perturbation F G a e v v0 P (order k)).2.1 (W k hk)

theorem finite_pair_retention (F G:Stages ι)(a e:ι→ℝ)(v:ℝ)(v0:0≤v)
    (P:StagePair F G a e v)(H J:Finset ι→ℝ)(H0:H ∅=0)(J0:J ∅=0)
    (HF:∀S,(S.card:ℝ)*H S=∑i∈S,F i (H (S.erase i)))
    (JF:∀S,(S.card:ℝ)*J S=∑i∈S,G i (J (S.erase i)))
    (S:Finset ι)(T:Finset κ)(w:κ→ℝ)(order:κ→List ι)
    (W:∀k∈T,0≤w k)
    (R r:ℝ)
    (RE:R=∑k∈T,w k*compose F (order k))
    (rE:r=∑k∈T,w k*compose G (order k))
    (R0:sumA a S/2+v≤R)(RP:0<R)(rP:0<r)
    (B:(4000/4173:ℝ)<H S/R):
    (4000/4173:ℝ)-budget e S+diagonal a e S/(2*R)<J S/r:=by
  apply ratio_pair_transfer (H S) R (J S) r (sumA a S) v (budget e S) (diagonal a e S)
  · exact sum_nonneg (fun i _=>P.a0 i)
  · exact v0
  · exact sum_nonneg (fun i _=>P.e0 i)
  · exact sum_nonneg (fun i _=>mul_nonneg (P.a0 i) (P.e0 i))
  · exact R0
  · exact RP
  · exact rP
  · exact (hidden_perturbation F G a e v v0 P H J H0 J0 HF JF S).1
  · rw [RE,rE]
    exact known_average_mono F G a e v v0 P T w order W
  · exact B
  · exact hidden_pair_perturbation F G a e v v0 P H J H0 J0 HF JF S

/-- A concrete small-total-spike-probability regime in which the sharp
three-offer constant is strictly beaten. -/
theorem rare_probability_margin :
    (267+4*Real.sqrt 102)/321<(4000/4173:ℝ)-1/1200:=by
  have E:0<(((4000/4173:ℝ)-1/1200)*321-267)/4:=by norm_num
  have K:(Real.sqrt (102:ℝ))^2=102:=Real.sq_sqrt (by norm_num)
  have S:0≤Real.sqrt (102:ℝ):=Real.sqrt_nonneg _
  have B:102<((((4000/4173:ℝ)-1/1200)*321-267)/4)^2:=by norm_num
  have X:Real.sqrt (102:ℝ)<(((4000/4173:ℝ)-1/1200)*321-267)/4:=by
    by_contra C
    have I:=mul_nonneg (sub_nonneg.mpr (le_of_not_gt C)) (show 0≤Real.sqrt (102:ℝ)+(((4000/4173:ℝ)-1/1200)*321-267)/4 by linarith)
    nlinarith only [I,K,B]
  linarith only [X]

theorem rare_probability_retention (h r e diag R:ℝ)(E:e≤1/1200)(D:0≤diag)(R0:0<R)
    (B:(4000/4173:ℝ)-e+diag/(2*R)<h/r):
    (267+4*Real.sqrt 102)/321<h/r:=by
  have Q:0≤diag/(2*R):=div_nonneg D (by positivity)
  linarith only [B,rare_probability_margin,E,Q]

#print axioms known_average_mono
#print axioms finite_pair_retention
#print axioms rare_probability_margin
#print axioms rare_probability_retention
end
end MathProofs.TwoSureAffineSpike
