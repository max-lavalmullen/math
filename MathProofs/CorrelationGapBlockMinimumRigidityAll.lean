import MathProofs.CorrelationGapBlockMinimumRigidity0
import MathProofs.CorrelationGapBlockMinimumRigidity1
import MathProofs.CorrelationGapBlockMinimumRigidity2
import MathProofs.CorrelationGapBlockMinimumFinite1
import MathProofs.CorrelationGapBlockMinimumFinite2
import MathProofs.CorrelationGapBlockMinimumFinite3
import MathProofs.CorrelationGapBlockMinimumFinite4
import MathProofs.CorrelationGapBlockMinimumFinite5
import MathProofs.CorrelationGapBlockMinimumRigidityDistance
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0

def UniqueMinimumLaw (L:ℕ):Prop :=
  ∀q r:Law (Ground 3 L),IsPI q (fun _=>1/3)→IsPI r (fun _=>1/3)→
    expect q coverage=sharpMinValue L→expect r coverage=sharpMinValue L→ gridProb q=gridProb r

theorem unique_except_three (L:ℕ)(hL:0< L)(hne:L≠ 3):UniqueMinimumLaw L:=by
  intro q r hq hr Q R
  by_cases H:L< 6
  · interval_cases L
    · exact ((FiniteMinimum1.rigidity q hq).mp Q).trans ((FiniteMinimum1.rigidity r hr).mp R).symm
    · exact ((FiniteMinimum2.rigidity q hq).mp Q).trans ((FiniteMinimum2.rigidity r hr).mp R).symm
    · contradiction
    · exact ((FiniteMinimum4.rigidity q hq).mp Q).trans ((FiniteMinimum4.rigidity r hr).mp R).symm
    · exact ((FiniteMinimum5.rigidity q hq).mp Q).trans ((FiniteMinimum5.rigidity r hr).mp R).symm
  · have E:∃m:ℕ,2≤ m∧(L=3*m∨L=3*m+1∨L=3*m+2):=by
      refine ⟨L/3,by omega,?_⟩
      omega
    obtain ⟨m,hm,E|E|E⟩:=E
    · subst L
      exact ((MathProofs.CorrelationGapBlockMinimumGrid.R0.residue_rigidity m hm q hq).mp Q).trans
        ((MathProofs.CorrelationGapBlockMinimumGrid.R0.residue_rigidity m hm r hr).mp R).symm
    · subst L
      exact ((MathProofs.CorrelationGapBlockMinimumGrid.R1.residue_rigidity m hm q hq).mp Q).trans
        ((MathProofs.CorrelationGapBlockMinimumGrid.R1.residue_rigidity m hm r hr).mp R).symm
    · subst L
      exact ((MathProofs.CorrelationGapBlockMinimumGrid.R2.residue_rigidity m hm q hq).mp Q).trans
        ((MathProofs.CorrelationGapBlockMinimumGrid.R2.residue_rigidity m hm r hr).mp R).symm

theorem three_min_tv (t u:ℝ):
    tvDistance (massN FiniteMinimum3.point (FiniteMinimum3.weight t))
      (massN FiniteMinimum3.point (FiniteMinimum3.weight u))=4*|t-u|:=by
  rw [massN_tv FiniteMinimum3.point FiniteMinimum3.point_inj]
  have A:u-t=-(t-u):=by ring
  have B:3*t-3*u=3*(t-u):=by ring
  have C:3*u-3*t=-(3*(t-u)):=by ring
  norm_num [FiniteMinimum3.weight,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  rw [A,B,C]
  simp only [abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem three_distance_range (d:ℝ):
    (∃q r:Law (Ground 3 3),IsPI q (fun _=>1/3)∧IsPI r (fun _=>1/3)∧
      expect q coverage=sharpMinValue 3∧expect r coverage=sharpMinValue 3∧
      tvDistance (gridProb q) (gridProb r)=d)↔0≤ d∧d≤ 2/3:=by
  constructor
  · rintro ⟨q,r,hq,hr,Q,R,E⟩
    obtain ⟨t,t0,t1,T⟩:=(FiniteMinimum3.rigidity q hq).mp Q
    obtain ⟨u,u0,u1,U⟩:=(FiniteMinimum3.rigidity r hr).mp R
    rw [T,U,three_min_tv] at E
    have H:|t-u|≤ 1/6:=abs_le.mpr ⟨by linarith,by linarith⟩
    constructor <;> linarith [abs_nonneg (t-u)]
  · rintro ⟨d0,d1⟩
    obtain ⟨q,hq,Q,T⟩:=FiniteMinimum3.all_laws_realized (d/4) (by linarith) (by linarith)
    obtain ⟨r,hr,R,U⟩:=FiniteMinimum3.all_laws_realized 0 (by norm_num) (by norm_num)
    refine ⟨q,r,hq,hr,Q,R,?_⟩
    rw [T,U,three_min_tv,sub_zero,abs_of_nonneg (by linarith : 0≤ d/4)]
    ring

theorem unique_iff (L:ℕ)(hL:0< L):UniqueMinimumLaw L↔L≠ 3:=by
  constructor
  · intro H E
    subst L
    obtain ⟨q,r,hq,hr,Q,R,D⟩:=(three_distance_range (2/3)).mpr (by norm_num)
    rw [H q r hq hr Q R] at D
    unfold tvDistance at D
    norm_num at D
  · exact unique_except_three L hL

#print axioms unique_except_three
#print axioms three_min_tv
#print axioms three_distance_range
#print axioms unique_iff
end
end MathProofs.CorrelationGapBlockGridReduction
