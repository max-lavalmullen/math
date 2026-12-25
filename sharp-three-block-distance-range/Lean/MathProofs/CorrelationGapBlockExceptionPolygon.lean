import MathProofs.CorrelationGapBlockExceptionEquality
import MathProofs.CorrelationGapBlockGridSharpStability
namespace MathProofs.CorrelationGapBlockGridReduction.Small12
open Finset hiding expect
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000

def sixTypes:Fin 6→Triple:=![(0,0,9),(0,0,10),(4,4,4),(3,4,4),(12,12,12),(3,3,4)]
def sixGrid (i:Fin 6):SortedGrid 12:=
  tripleToGrid (sixTypes i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
theorem sixGrid_inj:Function.Injective sixGrid:=by
  intro i j E
  have H:=congrArg toTriple E
  change sixTypes i=sixTypes j at H
  fin_cases i <;> fin_cases j <;> norm_num [sixTypes] at H ⊢
theorem tight_iff_grid (x:SortedGrid 12):toTriple x∈tightTypes↔∃i,x=sixGrid i:=by
  constructor
  · intro H
    simp only [tightTypes,List.mem_cons,List.not_mem_nil,or_false] at H
    rcases H with H|H|H|H|H|H
    all_goals first
      | exact ⟨0,(toTriple_injective 12) H⟩
      | exact ⟨1,(toTriple_injective 12) H⟩
      | exact ⟨2,(toTriple_injective 12) H⟩
      | exact ⟨3,(toTriple_injective 12) H⟩
      | exact ⟨4,(toTriple_injective 12) H⟩
      | exact ⟨5,(toTriple_injective 12) H⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> decide

def sixWeights (t ε:ℝ):Fin 6→ℝ:=
  ![16/9-136*t-11*ε/24,108*t-4/3+3*ε/8,
    29/9-189*t+11*ε/24,216*t-8/3-11*ε/8,t,ε]
def sixMass (w:Fin 6→ℝ)(x:SortedGrid 12):ℝ:=∑i,w i*pointMass (sixGrid i) x
theorem sixMass_eval (w:Fin 6→ℝ)(i:Fin 6):sixMass w (sixGrid i)=w i:=by
  unfold sixMass pointMass
  simp_rw [sixGrid_inj.eq_iff]
  simp
theorem sixMass_off (w:Fin 6→ℝ)(x:SortedGrid 12)(H:∀i,x≠sixGrid i):sixMass w x=0:=by
  simp [sixMass,pointMass,H]
theorem sixMass_weighted_sum (w:Fin 6→ℝ)(f:SortedGrid 12→ℝ):
    ∑x,sixMass w x*f x=∑i,w i*f (sixGrid i):=by
  unfold sixMass
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_assoc,←mul_sum,pointMass_sum_mul]
theorem support_to_six (p:SortedGrid 12→ℝ)(H:∀x,toTriple x∉tightTypes→p x=0):
    p=sixMass (fun i=>p (sixGrid i)):=by
  funext x
  by_cases E:∃i,x=sixGrid i
  · obtain ⟨i,rfl⟩:=E;rw [sixMass_eval]
  · have N:∀i,x≠sixGrid i:=fun i h=>E ⟨i,h⟩
    rw [sixMass_off _ _ N,H x (fun h=>E ((tight_iff_grid x).mp h))]

theorem six_weights_from_moments (w:Fin 6→ℝ)(M:GridMoments (sixMass w)):
    w=sixWeights (w 4) (w 5):=by
  have A:=M 0
  have B:=M 1
  have C:=M 2
  have D:=M 3
  simp only [sixMass_weighted_sum,gridFeature,momentVector] at A B C D
  norm_num [sixGrid,toTriple_tripleToGrid,sixTypes,tripleS,tripleD,tripleC,
    Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,
    show (Fin.succ (2:Fin 5):Fin 6)=3 from rfl,
    show (Fin.succ (Fin.succ (2:Fin 4)):Fin 6)=4 from rfl,
    show (Fin.succ (Fin.succ (Fin.succ (2:Fin 3))):Fin 6)=5 from rfl] at A B C D
  change w 0*0+(w 1*0+(w 2*48+(w 3*40+(w 4*432+w 5*33))))=48 at D
  norm_num at D
  funext i
  fin_cases i
  · change w 0=16/9-136*w 4-11*w 5/24
    linarith only [A,B,C,D]
  · change w 1=108*w 4-4/3+3*w 5/8
    linarith only [A,B,C,D]
  · change w 2=29/9-189*w 4+11*w 5/24
    linarith only [A,B,C,D]
  · change w 3=216*w 4-8/3-11*w 5/8
    linarith only [A,B,C,D]
  · rfl
  · rfl
theorem six_weights_moments (t ε:ℝ):GridMoments (sixMass (sixWeights t ε)):=by
  intro i
  rw [sixMass_weighted_sum]
  fin_cases i <;>
    norm_num [gridFeature,momentVector,sixGrid,toTriple_tripleToGrid,sixTypes,sixWeights,
      tripleS,tripleD,tripleC,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring
theorem six_realizable (t ε:ℝ)(H:∀i,0≤sixWeights t ε i):
    ∃q:Law (Ground 3 12),IsPI q (fun _=>1/3)∧gridProb q=sixMass (sixWeights t ε):=by
  have N:∀x,0≤sixMass (sixWeights t ε) x:=by
    intro x;unfold sixMass
    exact sum_nonneg (fun i _=>mul_nonneg (H i) (by unfold pointMass;split_ifs <;> norm_num))
  exact gridMoments_realize (by decide:1<12) _ N (six_weights_moments t ε)

theorem exceptional_polygon (q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3)):
    (∀q':Law (Ground 3 12),IsPI q' (fun _=>1/3)→expect q' coverage=threeOpt 12→
      (29744/7)*(threeOpt 12-expect q coverage)≤tvDistance (gridProb q) (gridProb q'))↔
      ∃t ε:ℝ,(∀i,0≤sixWeights t ε i)∧gridProb q=sixMass (sixWeights t ε):=by
  rw [exceptional_sharp_iff q hq]
  constructor
  · intro H
    let w:Fin 6→ℝ:=fun i=>gridProb q (sixGrid i)
    have E:gridProb q=sixMass w:=support_to_six _ H
    have M:=gridProb_has_moments (by decide:0<12) q hq
    rw [E] at M
    have F:=six_weights_from_moments w M
    refine ⟨w 4,w 5,?_,?_⟩
    · intro i
      rw [←F]
      exact gridProb_nonneg q hq _
    · rw [←F]
      exact E
  · rintro ⟨t,ε,H,E⟩ x hx
    rw [E]
    exact sixMass_off _ _ (fun i h=>hx ((tight_iff_grid x).mpr ⟨i,h⟩))
theorem every_polygon_realized (t ε:ℝ)(H:∀i,0≤sixWeights t ε i):
    ∃q:Law (Ground 3 12),IsPI q (fun _=>1/3)∧
      gridProb q=sixMass (sixWeights t ε)∧
      ∀q':Law (Ground 3 12),IsPI q' (fun _=>1/3)→expect q' coverage=threeOpt 12→
      (29744/7)*(threeOpt 12-expect q coverage)≤tvDistance (gridProb q) (gridProb q'):=by
  obtain ⟨q,hq,E⟩:=six_realizable t ε H
  exact ⟨q,hq,E,(exceptional_polygon q hq).mpr ⟨t,ε,H,E⟩⟩
theorem polygon_max_offmass (t ε:ℝ)(H:∀i,0≤sixWeights t ε i):ε≤32/429:=by
  have A:=H 0
  have B:=H 3
  change 0≤16/9-136*t-11*ε/24 at A
  change 0≤216*t-8/3-11*ε/8 at B
  linarith only [A,B]
theorem polygon_max_attained :∀i,0≤sixWeights (1/78) (32/429) i:=by
  intro i
  fin_cases i <;> norm_num [sixWeights]
#print axioms exceptional_polygon
#print axioms every_polygon_realized
#print axioms polygon_max_offmass
#print axioms polygon_max_attained
end
end MathProofs.CorrelationGapBlockGridReduction.Small12
