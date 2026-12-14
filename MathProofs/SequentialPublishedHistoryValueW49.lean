import MathProofs.SequentialRandomizedHistory
import MathProofs.SequentialPublishedClaimsW38

open Filter
open scoped Topology
namespace MathProofs.SequentialRobustLearning

/-- The ordered-history randomized forecast game from the paper has the
    same value as its sufficient-count formulation, at every positive horizon. -/
theorem published_history_count_reduction_w49 (T : ℕ) (hT : 0 < T) :
    randomHistoryValue T = finiteValue T :=
  randomHistoryValue_eq_finiteValue T hT

/-- Consequently the Gaussian limit of the original ordered-history game
    is the same limit proved using the reduced count model. -/
theorem published_ordered_history_limit_w49 :
    Tendsto randomHistoryValue atTop (𝓝 gaussianValue) := by
  have he : finiteValue =ᶠ[atTop] randomHistoryValue :=
    (eventually_ge_atTop (1:ℕ)).mono fun T hT ↦
      (published_history_count_reduction_w49 T hT).symm
  exact paper_published_claims_w38.1.1.congr' he

#print axioms published_history_count_reduction_w49
#print axioms published_ordered_history_limit_w49
end MathProofs.SequentialRobustLearning
