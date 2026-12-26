import MathProofs.CorrelationGapBlockMinimumRigidity2
import MathProofs.CorrelationGapBlockMinimumActualStability
namespace MathProofs.CorrelationGapBlockMinimumGrid.R2Coord
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

def coordDen (m:ℝ):ℝ:=9*m^2 + 13*m + 4
def coordNum (m x y z:ℝ):Fin 4 → ℝ:=![3*m^2 - 2*m*x - 2*m*y - 2*m*z + 3*m + x^2 - x + y^2 - y + z^2 - z,27*m^4 - 18*m^3*x - 18*m^3*y - 18*m^3*z + 63*m^3 + 9*m^2*x*y + 9*m^2*x*z - 33*m^2*x + 9*m^2*y*z - 33*m^2*y - 33*m^2*z + 54*m^2 - m*x^2 + 13*m*x*y + 13*m*x*z - 18*m*x - m*y^2 + 13*m*y*z - 18*m*y - m*z^2 - 18*m*z + 22*m - x^2 + 4*x*y + 4*x*z - 3*x - y^2 + 4*y*z - 3*y - z^2 - 3*z + 4,-54*m^4 + 36*m^3*x + 36*m^3*y + 36*m^3*z - 90*m^3 - 18*m^2*x*y - 18*m^2*x*z + 51*m^2*x - 18*m^2*y*z + 51*m^2*y + 51*m^2*z - 36*m^2 + 5*m*x^2 - 26*m*x*y - 26*m*x*z + 16*m*x + 5*m*y^2 - 26*m*y*z + 16*m*y + 5*m*z^2 + 16*m*z + 4*x^2 - 8*x*y - 8*x*z + 4*y^2 - 8*y*z + 4*z^2,27*m^4 - 18*m^3*x - 18*m^3*y - 18*m^3*z + 27*m^3 + 9*m^2*x*y + 9*m^2*x*z - 18*m^2*x + 9*m^2*y*z - 18*m^2*y - 18*m^2*z - 12*m^2 - 4*m*x^2 + 13*m*x*y + 13*m*x*z + 4*m*x - 4*m*y^2 + 13*m*y*z + 4*m*y - 4*m*z^2 + 4*m*z - 12*m - 4*x^2 + 4*x*y + 4*x*z + 4*x - 4*y^2 + 4*y*z + 4*y - 4*z^2 + 4*z]
def alpha (m x y z:ℝ)(i:Fin 4):ℝ:=coordNum m x y z i/coordDen m
def hn (m:ℝ):ℝ:=8
def hd (m:ℝ):ℝ:=1
def hcoef (m:ℝ):ℝ:=hn m/hd m
def K (m:ℝ):ℝ:=hcoef m*(3*m+2)^3/2

theorem coordDen_pos (m:ℝ)(hm:2≤ m):0 < coordDen m:=by
  let u:=m-2
  have U:0≤ u:=by dsimp [u];linarith
  have E:coordDen m=9*u^2 + 49*u + 66:=by unfold coordDen;dsimp [u];ring
  rw [E]
  positivity

theorem hd_pos (m:ℝ)(hm:2≤ m):0 < hd m:=by
  let u:=m-2
  have U:0≤ u:=by dsimp [u];linarith
  have E:hd m=1:=by unfold hd <;> dsimp [u] <;> ring
  rw [E] <;> positivity

theorem coord_actual (m:ℕ)(hm:2≤ m)(v:SortedGrid (3*m+2)):
    gridCoordinate (R2.point m hm) v=alpha m (toTriple v).1 (toTriple v).2.1 (toTriple v).2.2:=by
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  have dn:coordDen m≠ 0:=(coordDen_pos m M).ne'
  have dt: (gridMatrix (R2.point m hm)).det≠ 0:=(R2.point_det_pos m hm).ne'
  have U:IsUnit (gridMatrix (R2.point m hm)):=(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr dt)
  apply Matrix.vecMul_injective_of_isUnit U
  change Matrix.vecMul (gridCoordinate (R2.point m hm) v) (gridMatrix (R2.point m hm))=Matrix.vecMul (alpha m (toTriple v).1 (toTriple v).2.1 (toTriple v).2.2) (gridMatrix (R2.point m hm))
  rw [gridCoordinate_reconstruct _ dt]
  have mh:1≤ m:=by omega
  have mh3:1≤ 3*m:=by omega
  funext j
  fin_cases j <;> simp [Matrix.vecMul,dotProduct,gridMatrix,gridFeature,R2.point,R2.roots,
    toTriple_tripleToGrid,alpha,coordNum,tripleS,tripleD,tripleC,
    Nat.cast_sub mh,Nat.cast_sub mh3,Nat.cast_sub (show 1≤ m*3 by omega),
    Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  all_goals push_cast;field_simp [dn];unfold coordDen;ring

theorem cost_actual (m:ℕ)(hm:2≤ m)(v:SortedGrid (3*m+2)):
    minCost (R2.z m) v=residual (R2.a m) (R2.b m) (R2.c m) (R2.d m)
      (toTriple v).1 (toTriple v).2.1 (toTriple v).2.2 / (3*(m:ℝ)+2)^3:=by
  unfold minCost gridCost R2.z Coeff.R poly residual
  push_cast
  ring

theorem opt_eq (m:ℕ)(hm:2≤ m):sharpMinValue (3*m+2)=exactGridValue (3*m+2) (R2.z m):=by
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  have H:=sharp_minimum_from_grid (3*m+2) (by omega) (R2.z m) (by norm_num [R2.z]) (R2.point m hm) (R2.weight m)
    (R2.weight_nonneg m M) (R2.moments m hm) (R2.neg_grid m hm) (R2.contact_zero m hm)
  have V:=all_sizes_minimum (3*m+2) (by omega)
  obtain ⟨p,hp,E⟩:=H.2
  obtain ⟨p',hp',E'⟩:=V.2
  have A:=H.1 p' hp'
  have B:=V.1 p hp
  linarith

#print axioms coord_actual
#print axioms cost_actual
#print axioms opt_eq
end
end MathProofs.CorrelationGapBlockMinimumGrid.R2Coord
