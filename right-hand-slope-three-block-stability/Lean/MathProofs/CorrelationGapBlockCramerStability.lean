import MathProofs.CorrelationGapBlockGridSharpStability
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 1500000

def gridNumerator {L:ℕ}(c:Fin 4→SortedGrid L)(x:SortedGrid L):Fin 4→ℝ:=
  Matrix.cramer (gridMatrix c)ᵀ (gridFeature x)
def gridNormNumerator {L:ℕ}(c:Fin 4→SortedGrid L)(x:SortedGrid L):ℝ:=
  (gridMatrix c).det+∑i,|gridNumerator c x i|
def gridResidual {L:ℕ}(z:Coeff)(x:SortedGrid L):ℝ:=
  z.R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2
theorem gridNumerator_eq {L:ℕ}(c:Fin 4→SortedGrid L)(hdet:(gridMatrix c).det≠0)(x:SortedGrid L)(i:Fin 4):
    gridNumerator c x i=(gridMatrix c).det*gridCoordinate c x i:=by
  have E:=Matrix.det_smul_inv_vecMul_eq_cramer_transpose (gridMatrix c) (gridFeature x) (isUnit_iff_ne_zero.mpr hdet)
  exact (congrFun E i).symm
theorem gridNormNumerator_eq {L:ℕ}(c:Fin 4→SortedGrid L)(hdet:0 < (gridMatrix c).det)(x:SortedGrid L):
    gridNormNumerator c x=(gridMatrix c).det*(1+∑i,|gridCoordinate c x i|):=by
  unfold gridNormNumerator
  simp_rw [gridNumerator_eq c hdet.ne',abs_mul,abs_of_pos hdet,←mul_sum]
  ring

def signReal (b:Bool):ℝ:=if b then 1 else -1
theorem signed_sum_bound (a:Fin 4→ℝ)(B:ℝ)
    (H:∀σ:Fin 4→Bool,(∑i,signReal (σ i)*a i)≤B):
    (∑i,|a i|)≤B:=by
  classical
  let σ:Fin 4→Bool:=fun i=>decide (0≤a i)
  have E:∀i,signReal (σ i)*a i=|a i|:=by
    intro i
    by_cases h:0≤a i
    · simp [signReal,σ,h,abs_of_nonneg h]
    · simp [signReal,σ,h,abs_of_neg (lt_of_not_ge h)]
  simpa only [E] using H σ

theorem sharp_cramer_stability {L:ℕ}(hL:1 < L)(z:Coeff)(he:0 < z.e)
    (opt:threeOpt L=exactGridValue L z)
    (c:Fin 4→SortedGrid L)(inj:Function.Injective c)(hdet:0 < (gridMatrix c).det)
    (w:Fin 4→ℝ)(wp:∀i,0 < w i)(wm:∑i,w i=1)
    (W:Matrix.vecMul w (gridMatrix c)=momentVector L)
    (Z:∀i,gridCost z (c i)=0)
    (v:SortedGrid L)(out:∀i,v≠c i)(vp:0 < gridResidual z v)
    (B:∀x,(∀i,x≠c i)→
        gridResidual z v*gridNormNumerator c x≤gridNormNumerator c v*gridResidual z x):
    let K:=z.e*(L:ℝ)^3*gridNormNumerator c v/(2*(gridMatrix c).det*gridResidual z v)
    (∀q:Law (Ground 3 L),IsPI q (fun _=>1/3)→
        tvDistance (gridProb q) (basisMass c w)≤K*(threeOpt L-expect q coverage)) ∧
    ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧0 < threeOpt L-expect q coverage∧
        tvDistance (gridProb q) (basisMass c w)=K*(threeOpt L-expect q coverage):=by
  let K:=z.e*(L:ℝ)^3*gridNormNumerator c v/(2*(gridMatrix c).det*gridResidual z v)
  have Lp:0 < (L:ℝ):=by exact_mod_cast (show 0 < L from by omega)
  have cancelCost (x:SortedGrid L):K*gridCost z x=
      gridNormNumerator c v*gridResidual z x/(2*(gridMatrix c).det*gridResidual z v):=by
    unfold K
    change (z.e*(L:ℝ)^3)*gridNormNumerator c v/(2*(gridMatrix c).det*gridResidual z v)*
        (gridResidual z x/(z.e*(L:ℝ)^3))=_
    field_simp [he.ne',Lp.ne',hdet.ne',vp.ne'] <;> ring
  have A:∀x,(∀i,x≠c i)→(1+∑i,|gridCoordinate c x i|)/2≤K*gridCost z x:=by
    intro x hx
    have H:=B x hx
    rw [gridNormNumerator_eq c hdet x] at H
    rw [cancelCost]
    have D:0 < 2*(gridMatrix c).det*gridResidual z v:=by positivity
    apply (le_div_iff₀ D).2
    nlinarith only [H]
  have C:0 < gridCost z v:=div_pos vp (by positivity)
  have V:(1+∑i,|gridCoordinate c v i|)/2=K*gridCost z v:=by
    rw [cancelCost,gridNormNumerator_eq c hdet v]
    field_simp [hdet.ne',vp.ne'] <;> ring
  exact sharp_grid_stability hL z he opt c inj hdet.ne' w wp wm W Z K A v out C V
#print axioms sharp_cramer_stability
end
end MathProofs.CorrelationGapBlockGridReduction
