import MathProofs.CorrelationGapBlockMinimumRigidity0
import MathProofs.CorrelationGapBlockMinimumActualStability
namespace MathProofs.CorrelationGapBlockMinimumGrid.R0Coord
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

def coordDen (m:ℝ):ℝ:=18*m^3 - 3*m^2 - 3*m
def coordNum (m x y z:ℝ):Fin 4 → ℝ:=![-27*m^4 + 18*m^3*x + 18*m^3*y + 18*m^3*z - 9*m^3 - 9*m^2*x*y - 9*m^2*x*z + 6*m^2*x - 9*m^2*y*z + 6*m^2*y + 6*m^2*z - 3*m*x*y - 3*m*x*z - 3*m*y*z,27*m^4 - 18*m^3*x - 18*m^3*y - 18*m^3*z - 9*m^3 + 9*m^2*x*y + 9*m^2*x*z + 6*m^2*x + 9*m^2*y*z + 6*m^2*y + 6*m^2*z - 9*m^2 + 2*m*x^2 - 5*m*x*y - 5*m*x*z + 4*m*x + 2*m*y^2 - 5*m*y*z + 4*m*y + 2*m*z^2 + 4*m*z + 3*m - x^2 - x - y^2 - y - z^2 - z,54*m^4 - 18*m^3*x - 18*m^3*y - 18*m^3*z - 18*m^3 + 6*m^2*x^2 - 6*m^2*x*y - 6*m^2*x*z + 3*m^2*x + 6*m^2*y^2 - 6*m^2*y*z + 3*m^2*y + 6*m^2*z^2 + 3*m^2*z - 3*m*x^2 + 6*m*x*y + 6*m*x*z - 3*m*y^2 + 6*m*y*z - 3*m*z^2,-54*m^4 + 18*m^3*x + 18*m^3*y + 18*m^3*z + 54*m^3 - 6*m^2*x^2 + 6*m^2*x*y + 6*m^2*x*z - 15*m^2*x - 6*m^2*y^2 + 6*m^2*y*z - 15*m^2*y - 6*m^2*z^2 - 15*m^2*z + 6*m^2 + m*x^2 + 2*m*x*y + 2*m*x*z - 4*m*x + m*y^2 + 2*m*y*z - 4*m*y + m*z^2 - 4*m*z - 6*m + x^2 + x + y^2 + y + z^2 + z]
def alpha (m x y z:ℝ)(i:Fin 4):ℝ:=coordNum m x y z i/coordDen m
def hn (m:ℝ):ℝ:=72*m^2 - 6*m - 10
def hd (m:ℝ):ℝ:=4*m^3 + 3*m^2 - 3*m
def hcoef (m:ℝ):ℝ:=hn m/hd m
def K (m:ℝ):ℝ:=hcoef m*(3*m+0)^3/2

theorem coordDen_pos (m:ℝ)(hm:2≤ m):0 < coordDen m:=by
  let u:=m-2
  have U:0≤ u:=by dsimp [u];linarith
  have E:coordDen m=18*u^3 + 105*u^2 + 201*u + 126:=by unfold coordDen;dsimp [u];ring
  rw [E]
  positivity

theorem hd_pos (m:ℝ)(hm:2≤ m):0 < hd m:=by
  let u:=m-2
  have U:0≤ u:=by dsimp [u];linarith
  have E:hd m=4*u^3 + 27*u^2 + 57*u + 38:=by unfold hd;dsimp [u];ring
  rw [E]
  positivity

theorem coord_actual (m:ℕ)(hm:2≤ m)(v:SortedGrid (3*m+0)):
    gridCoordinate (R0.point m hm) v=alpha m (toTriple v).1 (toTriple v).2.1 (toTriple v).2.2:=by
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  have dn:coordDen m≠ 0:=(coordDen_pos m M).ne'
  have dt: (gridMatrix (R0.point m hm)).det≠ 0:=(R0.point_det_pos m hm).ne'
  have U:IsUnit (gridMatrix (R0.point m hm)):=(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr dt)
  apply Matrix.vecMul_injective_of_isUnit U
  change Matrix.vecMul (gridCoordinate (R0.point m hm) v) (gridMatrix (R0.point m hm))=Matrix.vecMul (alpha m (toTriple v).1 (toTriple v).2.1 (toTriple v).2.2) (gridMatrix (R0.point m hm))
  rw [gridCoordinate_reconstruct _ dt]
  have mh:1≤ m:=by omega
  have mh3:1≤ 3*m:=by omega
  funext j
  fin_cases j <;> simp [Matrix.vecMul,dotProduct,gridMatrix,gridFeature,R0.point,R0.roots,
    toTriple_tripleToGrid,alpha,coordNum,tripleS,tripleD,tripleC,
    Nat.cast_sub mh,Nat.cast_sub mh3,Nat.cast_sub (show 1≤ m*3 by omega),
    Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  all_goals push_cast;field_simp [dn];unfold coordDen;ring

theorem cost_actual (m:ℕ)(hm:2≤ m)(v:SortedGrid (3*m+0)):
    minCost (R0.z m) v=residual (R0.a m) (R0.b m) (R0.c m) (R0.d m)
      (toTriple v).1 (toTriple v).2.1 (toTriple v).2.2 / (3*(m:ℝ)+0)^3:=by
  unfold minCost gridCost R0.z Coeff.R poly residual
  push_cast
  ring

theorem opt_eq (m:ℕ)(hm:2≤ m):sharpMinValue (3*m+0)=exactGridValue (3*m+0) (R0.z m):=by
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  have H:=sharp_minimum_from_grid (3*m+0) (by omega) (R0.z m) (by norm_num [R0.z]) (R0.point m hm) (R0.weight m)
    (R0.weight_nonneg m M) (R0.moments m hm) (R0.neg_grid m hm) (R0.contact_zero m hm)
  have V:=all_sizes_minimum (3*m+0) (by omega)
  obtain ⟨p,hp,E⟩:=H.2
  obtain ⟨p',hp',E'⟩:=V.2
  have A:=H.1 p' hp'
  have B:=V.1 p hp
  linarith

#print axioms coord_actual
#print axioms cost_actual
#print axioms opt_eq
end
end MathProofs.CorrelationGapBlockMinimumGrid.R0Coord
