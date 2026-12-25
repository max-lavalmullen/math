import MathProofs.CorrelationGapBlockExceptionPolygon
namespace MathProofs.CorrelationGapBlockGridReduction.Small12
open Finset hiding expect
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000

theorem polygon_gap_exact (q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3))
    (t ε:ℝ)(E:gridProb q=sixMass (sixWeights t ε)):
    threeOpt 12-expect q coverage=ε/2592:=by
  have G:=gridCost_gap (by decide:0<12) coeff (by norm_num [coeff,integerCoeff]) q hq
  rw [E,sixMass_weighted_sum,←exact_at_12] at G
  rw [←G]
  norm_num [sixWeights,sixGrid,sixTypes,toTriple_tripleToGrid,gridCost,coeff,integerCoeff,
    Coeff.R,poly,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem polygon_all_offmass (ε:ℝ)(he:0≤ε)(H:ε≤32/429):
    ∀i,0≤sixWeights (1/78) ε i:=by
  intro i
  fin_cases i <;> simp [sixWeights] <;> linarith

theorem exceptional_sharp_distance_range (d:ℝ):
    (∃q:Law (Ground 3 12),IsPI q (fun _=>1/3)∧
      (∀q':Law (Ground 3 12),IsPI q' (fun _=>1/3)→expect q' coverage=threeOpt 12→
        (29744/7)*(threeOpt 12-expect q coverage)≤tvDistance (gridProb q) (gridProb q'))∧
        (29744/7)*(threeOpt 12-expect q coverage)=d)↔
      0≤d∧d≤208/1701:=by
  constructor
  · rintro ⟨q,hq,S,E⟩
    obtain ⟨t,ε,H,M⟩:=(exceptional_polygon q hq).mp S
    rw [polygon_gap_exact q hq t ε M] at E
    have H0:=H 5
    change 0≤ε at H0
    have H1:=polygon_max_offmass t ε H
    constructor <;> linarith
  · rintro ⟨hd,hD⟩
    let ε:ℝ:=d*1134/1859
    have hε:0≤ε:=by unfold ε;positivity
    have H:ε≤32/429:=by unfold ε;linarith
    obtain ⟨q,hq,E,S⟩:=every_polygon_realized (1/78) ε (polygon_all_offmass ε hε H)
    refine ⟨q,hq,S,?_⟩
    rw [polygon_gap_exact q hq _ _ E]
    unfold ε
    ring

#print axioms polygon_gap_exact
#print axioms polygon_all_offmass
#print axioms exceptional_sharp_distance_range
end
end MathProofs.CorrelationGapBlockGridReduction.Small12
