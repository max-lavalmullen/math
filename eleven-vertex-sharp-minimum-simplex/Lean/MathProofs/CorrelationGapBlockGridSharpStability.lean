import MathProofs.CorrelationGapBlockCountGridLaw
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 1500000

def gridFeature {L:ℕ}(x:SortedGrid L):Fin 4→ℝ:=
  ![1,tripleS (toTriple x),tripleD (toTriple x),tripleC (toTriple x)]
def gridMatrix {L:ℕ}(c:Fin 4→SortedGrid L):Matrix (Fin 4) (Fin 4) ℝ:=fun i=>gridFeature (c i)
def gridCoordinate {L:ℕ}(c:Fin 4→SortedGrid L)(x:SortedGrid L):Fin 4→ℝ:=
  Matrix.vecMul (gridFeature x) (gridMatrix c)⁻¹
def GridMoments {L:ℕ}(p:SortedGrid L→ℝ):Prop:=
  ∀i, (∑x,p x*gridFeature x i)=momentVector L i

theorem gridCoordinate_reconstruct {L:ℕ}(c:Fin 4→SortedGrid L)(hdet:(gridMatrix c).det ≠ 0)(x:SortedGrid L):
    Matrix.vecMul (gridCoordinate c x) (gridMatrix c)=gridFeature x:=by
  unfold gridCoordinate
  rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),Matrix.vecMul_one]
theorem gridCoordinate_basis {L:ℕ}(c:Fin 4→SortedGrid L)(hdet:(gridMatrix c).det ≠ 0)(i:Fin 4):
    gridCoordinate c (c i)=basisCoord i:=by
  have U:IsUnit (gridMatrix c):=(Matrix.isUnit_iff_isUnit_det (gridMatrix c)).mpr (isUnit_iff_ne_zero.mpr hdet)
  apply Matrix.vecMul_injective_of_isUnit U
  change Matrix.vecMul (gridCoordinate c (c i)) (gridMatrix c)=Matrix.vecMul (basisCoord i) (gridMatrix c)
  rw [gridCoordinate_reconstruct c hdet]
  have E:basisCoord i = (Pi.single i (1:ℝ)):=by funext j;simp [basisCoord,Pi.single_apply]
  rw [E,Matrix.single_vecMul,one_smul]
  rfl
theorem gridCoordinate_sum {L:ℕ}(c:Fin 4→SortedGrid L)(hdet:(gridMatrix c).det ≠ 0)(x:SortedGrid L):
    ∑i,gridCoordinate c x i = 1:=by
  have E:=congrFun (gridCoordinate_reconstruct c hdet x) 0
  simpa [Matrix.vecMul,dotProduct,gridMatrix,gridFeature] using E
theorem gridProb_has_moments {L:ℕ}(hL:0 < L)(q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3)):
    GridMoments (gridProb q):=by
  have M:=gridProb_moments hL q hq
  intro i
  fin_cases i
  · simpa [gridFeature,momentVector] using M.1
  · simpa [gridFeature,momentVector] using M.2.1
  · simpa [gridFeature,momentVector] using M.2.2.1
  · simpa [gridFeature,momentVector] using M.2.2.2
theorem grid_coordinate_moment_relation {L:ℕ}(c:Fin 4→SortedGrid L)(hdet:(gridMatrix c).det ≠ 0)
    (p:SortedGrid L→ℝ)(w:Fin 4→ℝ)(H:Matrix.vecMul w (gridMatrix c)=momentVector L):
    GridMoments p↔∀i,w i=∑x,p x*gridCoordinate c x i:=by
  let v:Fin 4→ℝ:=fun i=>∑x,p x*gridCoordinate c x i
  have A:∀j,(Matrix.vecMul v (gridMatrix c)) j=∑x,p x*gridFeature x j:=by
    intro j
    unfold Matrix.vecMul dotProduct v
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp_rw [mul_assoc,←mul_sum]
    have E:=congrFun (gridCoordinate_reconstruct c hdet x) j
    unfold Matrix.vecMul dotProduct at E
    rw [E]
  constructor
  · intro P
    have E:Matrix.vecMul v (gridMatrix c)=momentVector L:=by funext j;rw [A,P]
    have U:IsUnit (gridMatrix c):=(Matrix.isUnit_iff_isUnit_det (gridMatrix c)).mpr (isUnit_iff_ne_zero.mpr hdet)
    have V:=Matrix.vecMul_injective_of_isUnit U (H.trans E.symm)
    intro i;exact congrFun V i
  · intro P j
    have E:w = v:=funext P
    rw [←A,←E,H]
theorem gridMoments_realize {L:ℕ}(hL:1 < L)(p:SortedGrid L→ℝ)(hn:∀x,0 ≤ p x)(H:GridMoments p):
    ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧gridProb q = p:=by
  apply gridLaw_realizable hL p hn
  · simpa [gridFeature,momentVector] using H 0
  · simpa [gridFeature,momentVector] using H 1
  · simpa [gridFeature,momentVector] using H 2
  · simpa [gridFeature,momentVector] using H 3

theorem sharp_grid_stability {L:ℕ}(hL:1 < L)(z:Coeff)(he:0 < z.e)
    (opt:threeOpt L = exactGridValue L z)
    (c:Fin 4→SortedGrid L)(inj:Function.Injective c)(hdet:(gridMatrix c).det ≠ 0)
    (w:Fin 4→ℝ)(wp:∀i,0 < w i)(wm:∑i,w i = 1)
    (W:Matrix.vecMul w (gridMatrix c)=momentVector L)
    (Z:∀i,gridCost z (c i)=0)
    (K:ℝ)(B:∀x,(∀i,x ≠ c i)→(1+∑i,|gridCoordinate c x i|)/2 ≤ K*gridCost z x)
    (v:SortedGrid L)(out:∀i,v ≠ c i)(vp:0 < gridCost z v)
    (winner:(1+∑i,|gridCoordinate c v i|)/2 = K*gridCost z v):
    (∀q:Law (Ground 3 L),IsPI q (fun _=>1/3)→
        tvDistance (gridProb q) (basisMass c w)≤K*(threeOpt L - expect q coverage)) ∧
    ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧0 < threeOpt L - expect q coverage∧
        tvDistance (gridProb q) (basisMass c w)=K*(threeOpt L - expect q coverage):=by
  have Lp:0 < L:=by omega
  have A:=gridCoordinate_basis c hdet
  constructor
  · intro q hq
    have E:∀i,w i=∑x,gridProb q x*gridCoordinate c x i:=
      (grid_coordinate_moment_relation c hdet (gridProb q) w W).mp (gridProb_has_moments Lp q hq)
    have D:=tv_cost_bound c inj (gridCoordinate c) (gridProb q) w (gridCost z) K E (gridProb_nonneg q hq) A Z B
    rw [gridCost_gap Lp z he q hq,←opt] at D
    exact D
  · obtain ⟨t,ht,hn,hm,H,HC,TV⟩:=sharp_direction_attained c inj w (gridCoordinate c) v (gridCost z)
      out wp wm (gridCoordinate_sum c hdet v) A Z
    let p:=perturbMass c w (gridCoordinate c) v t
    have M:GridMoments p:=(grid_coordinate_moment_relation c hdet p w W).mpr (fun i=>(H i).symm)
    obtain ⟨q,hq,E⟩:=gridMoments_realize hL p hn M
    have C:=gridCost_gap Lp z he q hq
    rw [E,←opt] at C
    change (∑x,p x*gridCost z x)=_ at HC
    rw [HC] at C
    refine ⟨q,hq,by rw [←C];exact mul_pos ht vp,?_⟩
    rw [E,←C]
    change tvDistance p (basisMass c w)=_ at TV
    rw [TV]
    linarith only [congrArg (fun x:ℝ=>t*x) winner]

#print axioms sharp_grid_stability
end
end MathProofs.CorrelationGapBlockGridReduction
