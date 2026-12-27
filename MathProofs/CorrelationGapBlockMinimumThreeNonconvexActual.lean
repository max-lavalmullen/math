import MathProofs.CorrelationGapBlockMinimumThreeNonconvex
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.Nonconvex
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 600000

/-- The nonconvexity witnesses are realized by actual pairwise-independent
bit laws; the midpoint count law is also realized independently. -/
theorem actual_witnesses:
    ∃p q r:Law (Ground 3 3),IsPI p (fun _=>1/3)∧IsPI q (fun _=>1/3)∧IsPI r (fun _=>1/3)∧
      gridProb p=P∧gridProb q=Q∧gridProb r=R∧
      (∀t:ℝ,0 ≤ t → t ≤ 1/6 → 1/2≤ tvDistance (gridProb p) (massN pt (weight t)))∧
      (∀t:ℝ,0 ≤ t → t ≤ 1/6 → 1/2≤ tvDistance (gridProb q) (massN pt (weight t)))∧
      (∃t:ℝ,0 ≤ t∧t ≤ 1/6∧tvDistance (gridProb p) (massN pt (weight t))=1/2)∧
      (∃t:ℝ,0 ≤ t∧t ≤ 1/6∧tvDistance (gridProb q) (massN pt (weight t))=1/2)∧
      (∃t:ℝ,0 ≤ t∧t ≤ 1/6∧tvDistance (gridProb r) (massN pt (weight t))=17/36)∧
      (∀x,gridProb r x=(gridProb p x+gridProb q x)/2)∧
      expect p coverage-sharpMinValue 3=1/216∧
      expect q coverage-sharpMinValue 3=1/216∧
      expect r coverage-sharpMinValue 3=1/216:=by
  obtain ⟨p,hp,Pp⟩:=gridMoments_realize (by decide:1 < 3) P nnP momP
  obtain ⟨q,hq,Qq⟩:=gridMoments_realize (by decide:1 < 3) Q nnQ momQ
  obtain ⟨r,hr,Rr⟩:=gridMoments_realize (by decide:1 < 3) R nnR momR
  have C (s:Law (Ground 3 3))(hs:IsPI s (fun _=>1/3))(E:(∑x,gridProb s x*gridProd x)=11/24):
      expect s coverage-sharpMinValue 3=1/216:=by
    have H:=gridProd_gap (by decide:0 < 3) s hs
    rw [E] at H
    norm_num [sharpMinValue] at H ⊢
    linarith only [H]
  refine ⟨p,q,r,hp,hq,hr,Pp,Qq,Rr,?_,?_,?_,?_,?_,?_,C p hp (by rw [Pp,prodP]),C q hq (by rw [Qq,prodQ]),C r hr (by rw [Rr,prodR])⟩
  · intro t h1 h2
    rw [Pp]
    exact lowerP t
  · intro t h1 h2
    rw [Qq]
    exact lowerQ t
  · exact ⟨1/24,by norm_num,by norm_num,by rw [Pp,distanceP]⟩
  · exact ⟨1/18,by norm_num,by norm_num,by rw [Qq,distanceQ]⟩
  · exact ⟨1/18,by norm_num,by norm_num,by rw [Rr,distanceR]⟩
  · intro x
    rw [Pp,Qq,Rr,midpoint]
#print axioms actual_witnesses
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.Nonconvex
