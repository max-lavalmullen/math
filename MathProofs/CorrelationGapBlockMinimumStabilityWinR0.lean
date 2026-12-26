import MathProofs.CorrelationGapBlockMinimumStabilityCoordR0
namespace MathProofs.CorrelationGapBlockMinimumGrid.R0Win
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

def witness (m:ℕ)(hm:3≤ m):SortedGrid (3*m+0):=tripleToGrid (m - 1,m - 1,m) (by dsimp;omega) (by dsimp;omega)
def valNum (m:ℝ):Fin 4  →  ℝ:=![-9*m^2 - 3*m,9*m^2 - 5*m,36*m^3 - 12*m^2,-18*m^3 + 9*m^2 + 5*m]
def signedNum (m:ℝ):Fin 4  →  ℝ:=![9*m^2 + 3*m,9*m^2 - 5*m,36*m^3 - 12*m^2,18*m^3 - 9*m^2 - 5*m]
def rnum (m:ℝ):ℝ:=4*m^3 + 3*m^2 - 3*m
def rden (m:ℝ):ℝ:=18*m^2 - 3*m - 3

theorem witness_out (m:ℕ)(hm:3≤ m)(i:Fin 4):witness m hm≠ R0.point m (by omega) i:=by
  intro E
  have H:=congrArg toTriple E
  fin_cases i <;> simp [witness,R0.point,R0.roots,toTriple_tripleToGrid] at H <;> omega

theorem val_eq (m:ℕ)(hm:3≤ m)(i:Fin 4):
    gridCoordinate (R0.point m (by omega)) (witness m hm) i=valNum m i/R0Coord.coordDen m:=by
  rw [R0Coord.coord_actual m (by omega)]
  have mh:1≤ m:=by omega
  fin_cases i <;> simp [witness,toTriple_tripleToGrid,R0Coord.alpha,R0Coord.coordNum,valNum,Nat.cast_sub mh]
  all_goals push_cast;congr 1;ring

theorem num_nonneg (m:ℝ)(hm:3≤ m)(i:Fin 4):0≤ signedNum m i:=by
  let u:=m-3
  have U:0≤ u:=by dsimp [u];linarith
  fin_cases i
  · change 0≤ signedNum m 0
    have E:signedNum m 0=9*u^2 + 57*u + 90:=by simp [signedNum] <;> dsimp [u] <;> ring
    rw [E] <;> positivity
  · change 0≤ signedNum m 1
    have E:signedNum m 1=9*u^2 + 49*u + 66:=by simp [signedNum] <;> dsimp [u] <;> ring
    rw [E] <;> positivity
  · change 0≤ signedNum m 2
    have E:signedNum m 2=36*u^3 + 312*u^2 + 900*u + 864:=by simp [signedNum] <;> dsimp [u] <;> ring
    rw [E] <;> positivity
  · change 0≤ signedNum m 3
    have E:signedNum m 3=18*u^3 + 153*u^2 + 427*u + 390:=by simp [signedNum] <;> dsimp [u] <;> ring
    rw [E] <;> positivity

theorem abs_val (m:ℕ)(hm:3≤ m)(i:Fin 4):
    |gridCoordinate (R0.point m (by omega)) (witness m hm) i|=signedNum m i/R0Coord.coordDen m:=by
  have M:3≤ (m:ℝ):=by exact_mod_cast hm
  have D:0 < R0Coord.coordDen m:=R0Coord.coordDen_pos m (by linarith)
  rw [val_eq m hm i,abs_div,abs_of_pos D]
  have N:=num_nonneg m M i
  fin_cases i
  · change |valNum m 0|/R0Coord.coordDen m=signedNum m 0/R0Coord.coordDen m
    have N:0≤ signedNum m 0:=num_nonneg m M 0
    have E:valNum m 0=-(signedNum m 0):=by simp [valNum,signedNum] <;> ring
    rw [E,abs_neg,abs_of_nonneg N]
  · change |valNum m 1|/R0Coord.coordDen m=signedNum m 1/R0Coord.coordDen m
    have N:0≤ signedNum m 1:=num_nonneg m M 1
    have E:valNum m 1=signedNum m 1:=by simp [valNum,signedNum]
    rw [E,abs_of_nonneg N]
  · change |valNum m 2|/R0Coord.coordDen m=signedNum m 2/R0Coord.coordDen m
    have N:0≤ signedNum m 2:=num_nonneg m M 2
    have E:valNum m 2=signedNum m 2:=by simp [valNum,signedNum]
    rw [E,abs_of_nonneg N]
  · change |valNum m 3|/R0Coord.coordDen m=signedNum m 3/R0Coord.coordDen m
    have N:0≤ signedNum m 3:=num_nonneg m M 3
    have E:valNum m 3=-(signedNum m 3):=by simp [valNum,signedNum] <;> ring
    rw [E,abs_neg,abs_of_nonneg N]

theorem residual_eq (m:ℕ)(hm:3≤ m):residual (R0.a m) (R0.b m) (R0.c m) (R0.d m)
    (toTriple (witness m hm)).1 (toTriple (witness m hm)).2.1 (toTriple (witness m hm)).2.2=rnum m/rden m:=by
  have M:3≤ (m:ℝ):=by exact_mod_cast hm
  have D:R0.den m≠ 0:=(R0.den_pos m (by linarith)).ne'
  let u:ℝ:=m-3
  have U:0≤ u:=by dsimp [u];linarith
  have E:rden m=18*u^2 + 105*u + 150:=by unfold rden <;> dsimp [u] <;> ring
  have P:0 < rden m:=by rw [E] <;> positivity
  have mh:1≤ m:=by omega
  simp [witness,toTriple_tripleToGrid,residual,R0.a,R0.b,R0.c,R0.d,R0.an,R0.bn,R0.cn,R0.dn,Nat.cast_sub mh]
  push_cast
  field_simp [D,P.ne']
  unfold rden rnum R0.den
  ring

theorem cost_pos (m:ℕ)(hm:3≤ m):0 < minCost (R0.z m) (witness m hm):=by
  rw [R0Coord.cost_actual m (by omega),residual_eq m hm]
  have M:3≤ (m:ℝ):=by exact_mod_cast hm
  let u:ℝ:=m-3
  have U:0≤ u:=by dsimp [u];linarith
  have E:rnum m=4*u^3 + 39*u^2 + 123*u + 126:=by unfold rnum <;> dsimp [u] <;> ring
  have F:rden m=18*u^2 + 105*u + 150:=by unfold rden <;> dsimp [u] <;> ring
  rw [E,F]
  positivity

theorem winner_eq (m:ℕ)(hm:3≤ m):
    (1+∑i,|gridCoordinate (R0.point m (by omega)) (witness m hm) i|)/2=R0Coord.K m*minCost (R0.z m) (witness m hm):=by
  have M:3≤ (m:ℝ):=by exact_mod_cast hm
  have D:R0Coord.coordDen m≠ 0:=(R0Coord.coordDen_pos m (by linarith)).ne'
  have H:R0Coord.hd m≠ 0:=(R0Coord.hd_pos m (by linarith)).ne'
  let u:ℝ:=m-3
  have U:0≤ u:=by dsimp [u];linarith
  have F:rden m=18*u^2 + 105*u + 150:=by unfold rden <;> dsimp [u] <;> ring
  have P:0 < rden m:=by rw [F] <;> positivity
  have HL:0 < 3*(m:ℝ)+0:=by linarith
  simp_rw [abs_val m hm,R0Coord.cost_actual m (by omega),residual_eq m hm]
  simp [R0Coord.K,R0Coord.hcoef,R0Coord.hn,signedNum,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  field_simp [D,H,P.ne',HL.ne']
  simp only [rnum,rden,R0Coord.coordDen,R0Coord.hd]
  ring

theorem zero_weight_ok (m:ℕ)(hm:3≤ m)(i:Fin 4)(Z:R0.weight m i=0):
    gridCoordinate (R0.point m (by omega)) (witness m hm) i≤ 0:=by
  have M:3≤ (m:ℝ):=by exact_mod_cast hm
  have D:0 < R0.massden m:=R0.massden_pos m (by linarith)
  have E:R0.massnum m i=0:=by simpa [R0.weight,D.ne'] using Z
  fin_cases i
  · change gridCoordinate (R0.point m (by omega)) (witness m hm) 0≤ 0
    rw [val_eq m hm 0]
    apply div_nonpos_of_nonpos_of_nonneg _ (R0Coord.coordDen_pos m (by linarith)).le
    have H:=num_nonneg m M 0
    simp [valNum,signedNum] at H ⊢
    linarith
  · exfalso
    simp [R0.massnum] at E <;> nlinarith
  · exfalso
    simp [R0.massnum] at E <;> nlinarith
  · exfalso
    simp [R0.massnum] at E <;> nlinarith

#print axioms witness_out
#print axioms cost_pos
#print axioms winner_eq
#print axioms zero_weight_ok
end
end MathProofs.CorrelationGapBlockMinimumGrid.R0Win
