import MathProofs.SequentialCompactPriorLimit

/-! Scaled priors and exact finite count mass normalization. -/
open scoped BigOperators
open MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

def scaledFinitePrior {A : ℝ} (T : ℕ) (ν : ProbabilityMeasure (StrengthInterval A)) : Measure ℝ :=
  Measure.map (fun a : StrengthInterval A ↦ localAccuracy T a) (ν : Measure _)

def scaledGaussianPrior {A : ℝ} (ν : ProbabilityMeasure (StrengthInterval A)) : Measure ℝ :=
  Measure.map (fun a : StrengthInterval A ↦ (a:ℝ)) (ν : Measure _)

theorem countLikelihood_sum_one (x : ℝ) (t : ℕ) (b : Bool) :
    ∑ k ∈ Finset.range (t+1), countLikelihood x t k b = 1 := by
  let p := if b then (1+x)/2 else (1-x)/2
  have h := add_pow p (1-p) t
  rw [show p+(1-p)=1 by ring,one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k hk
  change (t.choose k:ℝ)*p^k*(1-p)^(t-k) = _
  ring

theorem countProbability_sum_one (x : ℝ) (t : ℕ) :
    ∑ k ∈ Finset.range (t+1), countProbability x t k = 1 := by
  unfold countProbability
  rw [←Finset.sum_div,Finset.sum_add_distrib,countLikelihood_sum_one,countLikelihood_sum_one]
  norm_num

#print axioms countProbability_sum_one
end
end MathProofs.SequentialRobustLearning
