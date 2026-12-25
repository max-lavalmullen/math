import MathProofs.CorrelationGapBlockExceptionSegmentGeneral
import MathProofs.CorrelationGapBlockExceptionFinal
namespace MathProofs.CorrelationGapBlockGridReduction.Small12
open Finset hiding expect
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000
theorem exScore_gap_slack (d:IntCert)(Hm:checkMeta d=true)
    (q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3))
    (K:ℝ)(pen:SortedGrid 12→ℝ)
    (hy:(d.y 4:ℝ)*9*12^3≤(d.scale:ℝ)*K)
    (pt:∀x,exScore d x+pen x≤(d.y 0:ℝ)+(d.y 1:ℝ)*tripleS (toTriple x)+
      (d.y 2:ℝ)*tripleD (toTriple x)+(d.y 3:ℝ)*tripleC (toTriple x)+
      (d.y 4:ℝ)*(9*12^3*gridCost coeff x)):
    ∑x,gridProb q x*exScore d x≤(d.top:ℝ)+(d.scale:ℝ)*K*(threeOpt 12-expect q coverage)-
      ∑x,gridProb q x*pen x:=by
  have M:=gridProb_moments (by decide:0<12) q hq
  have G:=gridCost_gap (by decide:0<12) coeff (by norm_num [coeff,integerCoeff]) q hq
  rw [←exact_at_12] at G
  have Gp:0≤threeOpt 12-expect q coverage:=by
    rw [←G]
    apply sum_nonneg
    intro x _
    apply mul_nonneg (gridProb_nonneg q hq x)
    unfold gridCost
    apply div_nonneg
    · have N:=nonneg_grid (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2
      exact N (toTriple_le x).1 (toTriple_le x).2.1 (toTriple_le x).2.2
    · norm_num [coeff,integerCoeff]
  have C:∑x,gridProb q x*(exScore d x+pen x)≤
      ∑x,gridProb q x*((d.y 0:ℝ)+(d.y 1:ℝ)*tripleS (toTriple x)+
      (d.y 2:ℝ)*tripleD (toTriple x)+(d.y 3:ℝ)*tripleC (toTriple x)+
      (d.y 4:ℝ)*(9*12^3*gridCost coeff x)):=by
    apply sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (pt x) (gridProb_nonneg q hq x)
  have E:∑x,gridProb q x*((d.y 0:ℝ)+(d.y 1:ℝ)*tripleS (toTriple x)+
      (d.y 2:ℝ)*tripleD (toTriple x)+(d.y 3:ℝ)*tripleC (toTriple x)+
      (d.y 4:ℝ)*(9*12^3*gridCost coeff x)) =
      (d.y 0:ℝ)+12*(d.y 1:ℝ)+56*(d.y 2:ℝ)+48*(d.y 3:ℝ)+
       (d.y 4:ℝ)*9*12^3*(threeOpt 12-expect q coverage):=by
    simp_rw [mul_add,sum_add_distrib]
    simp_rw [←mul_assoc,mul_comm (gridProb q _)]
    simp_rw [mul_assoc,←mul_sum]
    have F:∑i,gridProb q i*(9*(12^3*gridCost coeff i))=(9*12^3)*(∑i,gridProb q i*gridCost coeff i):=by
      rw [mul_sum];apply sum_congr rfl;intro i _;ring
    rw [M.1,M.2.1,M.2.2.1,M.2.2.2,F,G]
    norm_num
    <;> ring
  rw [E] at C
  have H:=of_decide_eq_true Hm
  have Y:(d.y 0:ℝ)+12*(d.y 1:ℝ)+56*(d.y 2:ℝ)+48*(d.y 3:ℝ)≤d.top:=by
    exact_mod_cast H.2.2.1
  simp_rw [mul_add,sum_add_distrib] at C
  linarith only [C,Y,mul_le_mul_of_nonneg_right hy Gp]
theorem cert_dot_slack (d:IntCert)(Hm:checkMeta d=true)
    (q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3))
    (K:ℝ)(pen:SortedGrid 12→ℝ)
    (hy:(d.y 4:ℝ)*9*12^3≤(d.scale:ℝ)*K)
    (pt:∀x,exScore d x+pen x≤(d.y 0:ℝ)+(d.y 1:ℝ)*tripleS (toTriple x)+
      (d.y 2:ℝ)*tripleD (toTriple x)+(d.y 3:ℝ)*tripleC (toTriple x)+
      (d.y 4:ℝ)*(9*12^3*gridCost coeff x)):
    exDot (certVector d) (fun i=>gridProb q (exGrid i)) ≤
      max (exDot (certVector d) (exceptionWeights (1/81)))
          (exDot (certVector d) (exceptionWeights (2/153)))+
          (2*K*(threeOpt 12-expect q coverage)-exOff (gridProb q)
           -2/(d.scale:ℝ)*∑x,gridProb q x*pen x):=by
  have E:=exScore_gap_slack d Hm q hq K pen hy pt
  rw [score_decomp,meta_half d Hm] at E
  have Hp:=meta_pos d Hm
  have H:=mul_le_mul_of_nonneg_left E (show 0≤2/(d.scale:ℝ) by positivity)
  have D:exDot (certVector d) (fun i=>gridProb q (exGrid i))=
      2/(d.scale:ℝ)*∑i,gridProb q (exGrid i)*(d.f i:ℝ):=by
    unfold exDot certVector
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have A:2/(d.scale:ℝ)*((d.scale:ℝ)/2*exOff (gridProb q)+
        ∑i,gridProb q (exGrid i)*(d.f i:ℝ))=
        exOff (gridProb q)+2/(d.scale:ℝ)*(∑i,gridProb q (exGrid i)*(d.f i:ℝ)):=by
    field_simp [Hp.ne'] <;> ring
  have B:2/(d.scale:ℝ)*((d.top:ℝ)+(d.scale:ℝ)*K*(threeOpt 12-expect q coverage)-
      ∑x,gridProb q x*pen x)=
       2*(d.top:ℝ)/(d.scale:ℝ)+2*K*(threeOpt 12-expect q coverage)
       -2/(d.scale:ℝ)*∑x,gridProb q x*pen x:=by
    field_simp [Hp.ne'] <;> ring
  rw [A,B] at H
  rw [D,←cert_top d Hm]
  linarith only [H]

#print axioms cert_dot_slack
end
end MathProofs.CorrelationGapBlockGridReduction.Small12
