import MathProofs.CorrelationGapBlockMinimumActualStability
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0

def SharpMinimumTV (L:ℕ)(K:ℝ):Prop:=
  (∀q:Law (Ground 3 L),IsPI q (fun _=>1/3) →
    ∃r:Law (Ground 3 L),IsPI r (fun _=>1/3)∧expect r coverage=sharpMinValue L∧
      tvDistance (gridProb q) (gridProb r)≤ K*(expect q coverage-sharpMinValue L))∧
  ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧0 < expect q coverage-sharpMinValue L∧
    ∀r:Law (Ground 3 L),IsPI r (fun _=>1/3) → expect r coverage=sharpMinValue L →
      K*(expect q coverage-sharpMinValue L)≤ tvDistance (gridProb q) (gridProb r)

theorem minimum_tv_from_unique {L:ℕ}(hL:0 < L)(K:ℝ)(p:SortedGrid L → ℝ)
    (rigid:∀q:Law (Ground 3 L),IsPI q (fun _=>1/3) →
      (expect q coverage=sharpMinValue L↔gridProb q=p))
    (upper:∀q:Law (Ground 3 L),IsPI q (fun _=>1/3) →
      tvDistance (gridProb q) p≤ K*(expect q coverage-sharpMinValue L))
    (sharp:∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧0 < expect q coverage-sharpMinValue L∧
      tvDistance (gridProb q) p=K*(expect q coverage-sharpMinValue L)):
    SharpMinimumTV L K:=by
  constructor
  · intro q hq
    obtain ⟨r,hr,R⟩:=(all_sizes_minimum L hL).2
    exact ⟨r,hr,R,by rw [(rigid r hr).mp R];exact upper q hq⟩
  · obtain ⟨q,hq,G,E⟩:=sharp
    refine ⟨q,hq,G,?_⟩
    intro r hr R
    rw [(rigid r hr).mp R, E]

#print axioms minimum_tv_from_unique
end
end MathProofs.CorrelationGapBlockGridReduction
