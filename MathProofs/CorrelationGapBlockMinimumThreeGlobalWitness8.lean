import MathProofs.CorrelationGapBlockMinimumThreeGlobal8

import MathProofs.CorrelationGapBlockMinimumThreeGlobalWitnessCore

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S8

open MathProofs.CorrelationGapBlock

open MathProofs.CorrelationGapFinite

open Finset hiding expect

open Matrix

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

def winSign:Fin 5→Bool:=![(false),(false),(false),(false),(true)]
theorem sign_const (t:ℝ)(t0:0≤ t)(t1:t≤ 1/6):(∑i,weight t i*signReal (winSign i))≤(-1/3:ℝ):=by
  norm_num [weight,FiniteMinimum3.weight,winSign,signReal,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail] <;> linarith

def witnessRoots0:Fin 6→Triple:=![(0,0,1),(0,0,2),(0,0,3),(0,2,3),(1,1,1),(3,3,3)]
def witnessPoint0 (i:Fin 6):SortedGrid 3:=tripleToGrid (witnessRoots0 i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
def witnessWeight0:Fin 6→ℝ:=![(55/2964),(196/741),(196/2223),(55/2964),(839/1482),(98/2223)]
def witness0:SortedGrid 3→ℝ:=massN witnessPoint0 witnessWeight0
theorem witness_nonneg0:∀x,0≤ witness0 x:=massN_nonneg _ _ (by intro i;fin_cases i <;> norm_num [witnessWeight0])
theorem witness_moments0:GridMoments witness0:=by
  intro k
  unfold witness0
  rw [massN_weighted_sum]
  fin_cases k <;> norm_num [witnessPoint0,witnessRoots0,witnessWeight0,gridFeature,momentVector,toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
theorem witness_prod0:(∑x,witness0 x*gridProd x)=(137/78:ℝ):=by
  unfold witness0
  rw [massN_weighted_sum]
  norm_num [witnessPoint0,witnessRoots0,witnessWeight0,gridProd,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
theorem witness_sign0 (i:Fin 6):signReward pt winSign (witnessPoint0 i)=(![(1),(1),(1),(1),(1),(1)]:Fin 6→ℝ) i:=by
  fin_cases i

  · change signReward pt winSign (witnessPoint0 0)=1
    apply signReward_out
    intro k E
    have H:=congrArg toTriple E
    have N:∀k:Fin 5,witnessRoots0 0≠FiniteMinimum3.roots k:=by decide +kernel
    exact N k (by simpa only [witnessPoint0,pt,FiniteMinimum3.point,toTriple_tripleToGrid] using H)

  · change signReward pt winSign (witnessPoint0 1)=1
    apply signReward_out
    intro k E
    have H:=congrArg toTriple E
    have N:∀k:Fin 5,witnessRoots0 1≠FiniteMinimum3.roots k:=by decide +kernel
    exact N k (by simpa only [witnessPoint0,pt,FiniteMinimum3.point,toTriple_tripleToGrid] using H)

  · change signReward pt winSign (witnessPoint0 2)=1
    apply signReward_out
    intro k E
    have H:=congrArg toTriple E
    have N:∀k:Fin 5,witnessRoots0 2≠FiniteMinimum3.roots k:=by decide +kernel
    exact N k (by simpa only [witnessPoint0,pt,FiniteMinimum3.point,toTriple_tripleToGrid] using H)

  · change signReward pt winSign (witnessPoint0 3)=1
    apply signReward_out
    intro k E
    have H:=congrArg toTriple E
    have N:∀k:Fin 5,witnessRoots0 3≠FiniteMinimum3.roots k:=by decide +kernel
    exact N k (by simpa only [witnessPoint0,pt,FiniteMinimum3.point,toTriple_tripleToGrid] using H)

  · change signReward pt winSign (witnessPoint0 4)=(1:ℝ)
    rw [show witnessPoint0 4=pt 4 by rfl,signReward_eval pt FiniteMinimum3.point_inj]
    norm_num [winSign,signReal] <;> decide

  · change signReward pt winSign (witnessPoint0 5)=1
    apply signReward_out
    intro k E
    have H:=congrArg toTriple E
    have N:∀k:Fin 5,witnessRoots0 5≠FiniteMinimum3.roots k:=by decide +kernel
    exact N k (by simpa only [witnessPoint0,pt,FiniteMinimum3.point,toTriple_tripleToGrid] using H)

theorem witness_score0:(∑x,witness0 x*signReward pt winSign x)=(-1/3:ℝ)+2*((0:ℝ)*((137/78:ℝ)-1/3)+(2/3:ℝ)):=by
  unfold witness0
  rw [massN_weighted_sum]
  simp_rw [witness_sign0]
  norm_num [witnessWeight0,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]

def witnessRoots1:Fin 4→Triple:=![(0,0,2),(0,0,3),(1,1,1),(3,3,3)]
def witnessPoint1 (i:Fin 4):SortedGrid 3:=tripleToGrid (witnessRoots1 i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
def witnessWeight1:Fin 4→ℝ:=![(2/7),(2/21),(4/7),(1/21)]
def witness1:SortedGrid 3→ℝ:=massN witnessPoint1 witnessWeight1
theorem witness_nonneg1:∀x,0≤ witness1 x:=massN_nonneg _ _ (by intro i;fin_cases i <;> norm_num [witnessWeight1])
theorem witness_moments1:GridMoments witness1:=by
  intro k
  unfold witness1
  rw [massN_weighted_sum]
  fin_cases k <;> norm_num [witnessPoint1,witnessRoots1,witnessWeight1,gridFeature,momentVector,toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
theorem witness_prod1:(∑x,witness1 x*gridProd x)=(13/7:ℝ):=by
  unfold witness1
  rw [massN_weighted_sum]
  norm_num [witnessPoint1,witnessRoots1,witnessWeight1,gridProd,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
theorem witness_sign1 (i:Fin 4):signReward pt winSign (witnessPoint1 i)=(![(1),(1),(1),(1)]:Fin 4→ℝ) i:=by
  fin_cases i

  · change signReward pt winSign (witnessPoint1 0)=1
    apply signReward_out
    intro k E
    have H:=congrArg toTriple E
    have N:∀k:Fin 5,witnessRoots1 0≠FiniteMinimum3.roots k:=by decide +kernel
    exact N k (by simpa only [witnessPoint1,pt,FiniteMinimum3.point,toTriple_tripleToGrid] using H)

  · change signReward pt winSign (witnessPoint1 1)=1
    apply signReward_out
    intro k E
    have H:=congrArg toTriple E
    have N:∀k:Fin 5,witnessRoots1 1≠FiniteMinimum3.roots k:=by decide +kernel
    exact N k (by simpa only [witnessPoint1,pt,FiniteMinimum3.point,toTriple_tripleToGrid] using H)

  · change signReward pt winSign (witnessPoint1 2)=(1:ℝ)
    rw [show witnessPoint1 2=pt 4 by rfl,signReward_eval pt FiniteMinimum3.point_inj]
    norm_num [winSign,signReal] <;> decide

  · change signReward pt winSign (witnessPoint1 3)=1
    apply signReward_out
    intro k E
    have H:=congrArg toTriple E
    have N:∀k:Fin 5,witnessRoots1 3≠FiniteMinimum3.roots k:=by decide +kernel
    exact N k (by simpa only [witnessPoint1,pt,FiniteMinimum3.point,toTriple_tripleToGrid] using H)

theorem witness_score1:(∑x,witness1 x*signReward pt winSign x)=(-1/3:ℝ)+2*((0:ℝ)*((13/7:ℝ)-1/3)+(2/3:ℝ)):=by
  unfold witness1
  rw [massN_weighted_sum]
  simp_rw [witness_sign1]
  norm_num [witnessWeight1,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]

theorem exact_segment (t:ℝ)(t0:0≤ t)(t1:t≤ 1):∃r:Law (Ground 3 3),IsPI r (fun _=>1/3)∧
    (∑x,gridProb r x*gridProd x)=(1-t)*(137/78)+t*(13/7)∧
    (∀s:ℝ,0≤ s→s≤ 1/6→(0:ℝ)*((1-t)*(137/78)+t*(13/7)-1/3)+(2/3:ℝ)≤tvDistance (gridProb r) (massN pt (weight s)))∧
    ∃s:ℝ,0≤ s∧s≤ 1/6∧tvDistance (gridProb r) (massN pt (weight s))=(0:ℝ)*((1-t)*(137/78)+t*(13/7)-1/3)+(2/3:ℝ):=by
  exact mix_family_realized witness0 witness1 witness_nonneg0 witness_nonneg1 witness_moments0 witness_moments1
    (137/78) (13/7) (0) (2/3) (by norm_num) witness_prod0 witness_prod1 winSign (-1/3) sign_const witness_score0 witness_score1 bound t t0 t1
#print axioms exact_segment
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S8
