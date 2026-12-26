import MathProofs.CorrelationGapBlockMinimumStabilityCoordR2
namespace MathProofs.CorrelationGapBlockMinimumGrid.R2Win
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

def witness (m:ℕ)(hm:9≤ m):SortedGrid (3*m+2):=tripleToGrid (m + 1,m + 1,m + 1) (by dsimp;omega) (by dsimp;omega)
def valNum (m:ℝ):Fin 4  →  ℝ:=![0,9*m^2 + 13*m + 4,-27*m^2 - 39*m - 12,27*m^2 + 39*m + 12]
def signedNum (m:ℝ):Fin 4  →  ℝ:=![0,9*m^2 + 13*m + 4,27*m^2 + 39*m + 12,27*m^2 + 39*m + 12]
def rnum (m:ℝ):ℝ:=1
def rden (m:ℝ):ℝ:=1

theorem witness_out (m:ℕ)(hm:9≤ m)(i:Fin 4):witness m hm≠ R2.point m (by omega) i:=by
  intro E
  have H:=congrArg toTriple E
  fin_cases i <;> simp [witness,R2.point,R2.roots,toTriple_tripleToGrid] at H <;> omega

theorem val_eq (m:ℕ)(hm:9≤ m)(i:Fin 4):
    gridCoordinate (R2.point m (by omega)) (witness m hm) i=valNum m i/R2Coord.coordDen m:=by
  rw [R2Coord.coord_actual m (by omega)]
  have mh:1≤ m:=by omega
  fin_cases i
  · simp only [witness,toTriple_tripleToGrid,R2Coord.alpha,valNum,Nat.cast_add,Nat.cast_one,Matrix.cons_val_zero]
    congr 1
    simp [R2Coord.coordNum] <;> ring
  all_goals simp [witness,toTriple_tripleToGrid,R2Coord.alpha,R2Coord.coordNum,valNum,Nat.cast_sub mh] <;> push_cast <;> congr 1 <;> ring

theorem num_nonneg (m:ℝ)(hm:9≤ m)(i:Fin 4):0≤ signedNum m i:=by
  let u:=m-9
  have U:0≤ u:=by dsimp [u];linarith
  fin_cases i
  · change 0≤ signedNum m 0
    have E:signedNum m 0=0:=by simp [signedNum] <;> dsimp [u] <;> ring
    rw [E] <;> positivity
  · change 0≤ signedNum m 1
    have E:signedNum m 1=9*u^2 + 175*u + 850:=by simp [signedNum] <;> dsimp [u] <;> ring
    rw [E] <;> positivity
  · change 0≤ signedNum m 2
    have E:signedNum m 2=27*u^2 + 525*u + 2550:=by simp [signedNum] <;> dsimp [u] <;> ring
    rw [E] <;> positivity
  · change 0≤ signedNum m 3
    have E:signedNum m 3=27*u^2 + 525*u + 2550:=by simp [signedNum] <;> dsimp [u] <;> ring
    rw [E] <;> positivity

theorem abs_val (m:ℕ)(hm:9≤ m)(i:Fin 4):
    |gridCoordinate (R2.point m (by omega)) (witness m hm) i|=signedNum m i/R2Coord.coordDen m:=by
  have M:9≤ (m:ℝ):=by exact_mod_cast hm
  have D:0 < R2Coord.coordDen m:=R2Coord.coordDen_pos m (by linarith)
  rw [val_eq m hm i,abs_div,abs_of_pos D]
  have N:=num_nonneg m M i
  fin_cases i
  · change |valNum m 0|/R2Coord.coordDen m=signedNum m 0/R2Coord.coordDen m
    have N:0≤ signedNum m 0:=num_nonneg m M 0
    have E:valNum m 0=signedNum m 0:=by simp [valNum,signedNum]
    rw [E,abs_of_nonneg N]
  · change |valNum m 1|/R2Coord.coordDen m=signedNum m 1/R2Coord.coordDen m
    have N:0≤ signedNum m 1:=num_nonneg m M 1
    have E:valNum m 1=signedNum m 1:=by simp [valNum,signedNum]
    rw [E,abs_of_nonneg N]
  · change |valNum m 2|/R2Coord.coordDen m=signedNum m 2/R2Coord.coordDen m
    have N:0≤ signedNum m 2:=num_nonneg m M 2
    have E:valNum m 2=-(signedNum m 2):=by simp [valNum,signedNum] <;> ring
    rw [E,abs_neg,abs_of_nonneg N]
  · change |valNum m 3|/R2Coord.coordDen m=signedNum m 3/R2Coord.coordDen m
    have N:0≤ signedNum m 3:=num_nonneg m M 3
    have E:valNum m 3=signedNum m 3:=by simp [valNum,signedNum]
    rw [E,abs_of_nonneg N]

theorem residual_eq (m:ℕ)(hm:9≤ m):residual (R2.a m) (R2.b m) (R2.c m) (R2.d m)
    (toTriple (witness m hm)).1 (toTriple (witness m hm)).2.1 (toTriple (witness m hm)).2.2=rnum m/rden m:=by
  have M:9≤ (m:ℝ):=by exact_mod_cast hm
  have D:R2.den m≠ 0:=(R2.den_pos m (by linarith)).ne'
  let u:ℝ:=m-9
  have U:0≤ u:=by dsimp [u];linarith
  have E:rden m=1:=by unfold rden <;> dsimp [u] <;> ring
  have P:0 < rden m:=by rw [E] <;> positivity
  have mh:1≤ m:=by omega
  simp [witness,toTriple_tripleToGrid,residual,R2.a,R2.b,R2.c,R2.d,R2.an,R2.bn,R2.cn,R2.dn,Nat.cast_sub mh]
  push_cast
  field_simp [D,P.ne']
  unfold rden rnum R2.den
  ring

theorem cost_pos (m:ℕ)(hm:9≤ m):0 < minCost (R2.z m) (witness m hm):=by
  rw [R2Coord.cost_actual m (by omega),residual_eq m hm]
  have M:9≤ (m:ℝ):=by exact_mod_cast hm
  let u:ℝ:=m-9
  have U:0≤ u:=by dsimp [u];linarith
  have E:rnum m=1:=by unfold rnum <;> dsimp [u] <;> ring
  have F:rden m=1:=by unfold rden <;> dsimp [u] <;> ring
  rw [E,F]
  positivity

theorem winner_eq (m:ℕ)(hm:9≤ m):
    (1+∑i,|gridCoordinate (R2.point m (by omega)) (witness m hm) i|)/2=R2Coord.K m*minCost (R2.z m) (witness m hm):=by
  have M:9≤ (m:ℝ):=by exact_mod_cast hm
  have D:R2Coord.coordDen m≠ 0:=(R2Coord.coordDen_pos m (by linarith)).ne'
  have H:R2Coord.hd m≠ 0:=(R2Coord.hd_pos m (by linarith)).ne'
  let u:ℝ:=m-9
  have U:0≤ u:=by dsimp [u];linarith
  have F:rden m=1:=by unfold rden <;> dsimp [u] <;> ring
  have P:0 < rden m:=by rw [F] <;> positivity
  have HL:0 < 3*(m:ℝ)+2:=by linarith
  simp_rw [abs_val m hm,R2Coord.cost_actual m (by omega),residual_eq m hm]
  simp [R2Coord.K,R2Coord.hcoef,R2Coord.hn,signedNum,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  field_simp [D,H,P.ne',HL.ne']
  simp only [rnum,rden,R2Coord.coordDen,R2Coord.hd]
  ring

theorem zero_weight_ok (m:ℕ)(hm:9≤ m)(i:Fin 4)(Z:R2.weight m i=0):
    gridCoordinate (R2.point m (by omega)) (witness m hm) i≤ 0:=by
  have M:9≤ (m:ℝ):=by exact_mod_cast hm
  have D:0 < R2.massden m:=R2.massden_pos m (by linarith)
  have E:R2.massnum m i=0:=by simpa [R2.weight,D.ne'] using Z
  fin_cases i
  · exfalso
    simp [R2.massnum] at E <;> first | nlinarith | (rcases E with E|E <;> nlinarith)
  · exfalso
    simp [R2.massnum] at E <;> first | nlinarith | (rcases E with E|E <;> nlinarith)
  · exfalso
    simp [R2.massnum] at E <;> first | nlinarith | (rcases E with E|E <;> nlinarith)
  · exfalso
    simp [R2.massnum] at E <;> first | nlinarith | (rcases E with E|E <;> nlinarith)

#print axioms witness_out
#print axioms cost_pos
#print axioms winner_eq
#print axioms zero_weight_ok
end
end MathProofs.CorrelationGapBlockMinimumGrid.R2Win
