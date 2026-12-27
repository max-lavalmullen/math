import MathProofs.CorrelationGapBlockMinimumThreeGlobalAll
import MathProofs.CorrelationGapBlockMinimumThreeNonconvexActual
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0

def WorstAt (q : Law (Ground 3 3)) (G : ℝ) : Prop :=
  IsPI q (fun _ => 1/3) ∧ 27*(expect q coverage-sharpMinValue 3)=G ∧
  ∀r : Law (Ground 3 3), IsPI r (fun _ => 1/3) →
    expect r coverage=sharpMinValue 3 → profile G ≤ tvDistance (gridProb q) (gridProb r)

/-- At the first right-hand kink the maximizing sorted-count laws are not convex. -/
theorem worst_family_not_convex :
    ∃p q r : Law (Ground 3 3),
      WorstAt p (1/8) ∧ WorstAt q (1/8) ∧ IsPI r (fun _ => 1/3) ∧
      27*(expect r coverage-sharpMinValue 3)=1/8 ∧
      (∀x,gridProb r x=(gridProb p x+gridProb q x)/2) ∧ ¬WorstAt r (1/8) := by
  obtain ⟨p,q,r,hp,hq,hr,P,Q,R,LP,LQ,EP,EQ,ER,M,GP,GQ,GR⟩ :=
    Nonconvex.actual_witnesses
  have H : profile (1/8)=1/2 := by rw [profile1 _ (by norm_num) (by norm_num)]; norm_num
  have p8:27*(expect p coverage-sharpMinValue 3)=1/8:=by rw [GP];norm_num
  have q8:27*(expect q coverage-sharpMinValue 3)=1/8:=by rw [GQ];norm_num
  have r8:27*(expect r coverage-sharpMinValue 3)=1/8:=by rw [GR];norm_num
  refine ⟨p,q,r,⟨hp,p8,?_⟩,⟨hq,q8,?_⟩,hr,r8,M,?_⟩
  · intro s hs smin
    obtain ⟨t,t0,t1,T⟩:=(FiniteMinimum3.rigidity s hs).mp smin
    rw [H,T]
    exact LP t t0 t1
  · intro s hs smin
    obtain ⟨t,t0,t1,T⟩:=(FiniteMinimum3.rigidity s hs).mp smin
    rw [H,T]
    exact LQ t t0 t1
  · intro A
    obtain ⟨t,t0,t1,T⟩:=ER
    obtain ⟨s,hs,smin,U⟩:=FiniteMinimum3.all_laws_realized t t0 t1
    have B:=A.2.2 s hs smin
    rw [H,U,T] at B
    norm_num at B
#print axioms worst_family_not_convex
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global
