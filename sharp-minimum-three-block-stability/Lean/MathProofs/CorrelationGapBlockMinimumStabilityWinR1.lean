import MathProofs.CorrelationGapBlockMinimumStabilityCoordR1
namespace MathProofs.CorrelationGapBlockMinimumGrid.R1Win
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

def witness (m:ℕ)(hm:2≤ m):SortedGrid (3*m+1):=tripleToGrid (m,m + 1,m + 1) (by dsimp;omega) (by dsimp;omega)
def valNum (m:ℝ):Fin 4  →  ℝ:=![-9*m^2 - 5*m,9*m^2 - 3*m,-18*m^3 - 9*m^2 + 5*m,36*m^3 + 12*m^2]
def signedNum (m:ℝ):Fin 4  →  ℝ:=![9*m^2 + 5*m,9*m^2 - 3*m,18*m^3 + 9*m^2 - 5*m,36*m^3 + 12*m^2]
def rnum (m:ℝ):ℝ:=4*m^3 - 3*m^2 - 3*m
def rden (m:ℝ):ℝ:=18*m^2 + 3*m - 3

theorem witness_out (m:ℕ)(hm:2≤ m)(i:Fin 4):witness m hm≠ R1.point m (by omega) i:=by
  intro E
  have H:=congrArg toTriple E
  fin_cases i <;> simp [witness,R1.point,R1.roots,toTriple_tripleToGrid] at H <;> omega

theorem val_eq (m:ℕ)(hm:2≤ m)(i:Fin 4):
    gridCoordinate (R1.point m (by omega)) (witness m hm) i=valNum m i/R1Coord.coordDen m:=by
  rw [R1Coord.coord_actual m (by omega)]
  have mh:1≤ m:=by omega
  fin_cases i <;> simp [witness,toTriple_tripleToGrid,R1Coord.alpha,R1Coord.coordNum,valNum,Nat.cast_sub mh]
  all_goals push_cast;congr 1;ring

theorem num_nonneg (m:ℝ)(hm:2≤ m)(i:Fin 4):0≤ signedNum m i:=by
  let u:=m-2
  have U:0≤ u:=by dsimp [u];linarith
  fin_cases i
  · change 0≤ signedNum m 0
    have E:signedNum m 0=9*u^2 + 41*u + 46:=by simp [signedNum] <;> dsimp [u] <;> ring
    rw [E] <;> positivity
  · change 0≤ signedNum m 1
    have E:signedNum m 1=9*u^2 + 33*u + 30:=by simp [signedNum] <;> dsimp [u] <;> ring
    rw [E] <;> positivity
  · change 0≤ signedNum m 2
    have E:signedNum m 2=18*u^3 + 117*u^2 + 247*u + 170:=by simp [signedNum] <;> dsimp [u] <;> ring
    rw [E] <;> positivity
  · change 0≤ signedNum m 3
    have E:signedNum m 3=36*u^3 + 228*u^2 + 480*u + 336:=by simp [signedNum] <;> dsimp [u] <;> ring
    rw [E] <;> positivity

theorem abs_val (m:ℕ)(hm:2≤ m)(i:Fin 4):
    |gridCoordinate (R1.point m (by omega)) (witness m hm) i|=signedNum m i/R1Coord.coordDen m:=by
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  have D:0 < R1Coord.coordDen m:=R1Coord.coordDen_pos m (by linarith)
  rw [val_eq m hm i,abs_div,abs_of_pos D]
  have N:=num_nonneg m M i
  fin_cases i
  · change |valNum m 0|/R1Coord.coordDen m=signedNum m 0/R1Coord.coordDen m
    have N:0≤ signedNum m 0:=num_nonneg m M 0
    have E:valNum m 0=-(signedNum m 0):=by simp [valNum,signedNum] <;> ring
    rw [E,abs_neg,abs_of_nonneg N]
  · change |valNum m 1|/R1Coord.coordDen m=signedNum m 1/R1Coord.coordDen m
    have N:0≤ signedNum m 1:=num_nonneg m M 1
    have E:valNum m 1=signedNum m 1:=by simp [valNum,signedNum]
    rw [E,abs_of_nonneg N]
  · change |valNum m 2|/R1Coord.coordDen m=signedNum m 2/R1Coord.coordDen m
    have N:0≤ signedNum m 2:=num_nonneg m M 2
    have E:valNum m 2=-(signedNum m 2):=by simp [valNum,signedNum] <;> ring
    rw [E,abs_neg,abs_of_nonneg N]
  · change |valNum m 3|/R1Coord.coordDen m=signedNum m 3/R1Coord.coordDen m
    have N:0≤ signedNum m 3:=num_nonneg m M 3
    have E:valNum m 3=signedNum m 3:=by simp [valNum,signedNum]
    rw [E,abs_of_nonneg N]

theorem residual_eq (m:ℕ)(hm:2≤ m):residual (R1.a m) (R1.b m) (R1.c m) (R1.d m)
    (toTriple (witness m hm)).1 (toTriple (witness m hm)).2.1 (toTriple (witness m hm)).2.2=rnum m/rden m:=by
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  have D:R1.den m≠ 0:=(R1.den_pos m (by linarith)).ne'
  let u:ℝ:=m-2
  have U:0≤ u:=by dsimp [u];linarith
  have E:rden m=18*u^2 + 75*u + 75:=by unfold rden <;> dsimp [u] <;> ring
  have P:0 < rden m:=by rw [E] <;> positivity
  have mh:1≤ m:=by omega
  simp [witness,toTriple_tripleToGrid,residual,R1.a,R1.b,R1.c,R1.d,R1.an,R1.bn,R1.cn,R1.dn,Nat.cast_sub mh]
  push_cast
  field_simp [D,P.ne']
  unfold rden rnum R1.den
  ring

theorem cost_pos (m:ℕ)(hm:2≤ m):0 < minCost (R1.z m) (witness m hm):=by
  rw [R1Coord.cost_actual m (by omega),residual_eq m hm]
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  let u:ℝ:=m-2
  have U:0≤ u:=by dsimp [u];linarith
  have E:rnum m=4*u^3 + 21*u^2 + 33*u + 14:=by unfold rnum <;> dsimp [u] <;> ring
  have F:rden m=18*u^2 + 75*u + 75:=by unfold rden <;> dsimp [u] <;> ring
  rw [E,F]
  positivity

theorem winner_eq (m:ℕ)(hm:2≤ m):
    (1+∑i,|gridCoordinate (R1.point m (by omega)) (witness m hm) i|)/2=R1Coord.K m*minCost (R1.z m) (witness m hm):=by
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  have D:R1Coord.coordDen m≠ 0:=(R1Coord.coordDen_pos m (by linarith)).ne'
  have H:R1Coord.hd m≠ 0:=(R1Coord.hd_pos m (by linarith)).ne'
  let u:ℝ:=m-2
  have U:0≤ u:=by dsimp [u];linarith
  have F:rden m=18*u^2 + 75*u + 75:=by unfold rden <;> dsimp [u] <;> ring
  have P:0 < rden m:=by rw [F] <;> positivity
  have HL:0 < 3*(m:ℝ)+1:=by linarith
  simp_rw [abs_val m hm,R1Coord.cost_actual m (by omega),residual_eq m hm]
  simp [R1Coord.K,R1Coord.hcoef,R1Coord.hn,signedNum,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  field_simp [D,H,P.ne',HL.ne']
  simp only [rnum,rden,R1Coord.coordDen,R1Coord.hd]
  ring

theorem zero_weight_ok (m:ℕ)(hm:2≤ m)(i:Fin 4)(Z:R1.weight m i=0):
    gridCoordinate (R1.point m (by omega)) (witness m hm) i≤ 0:=by
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  have D:0 < R1.massden m:=R1.massden_pos m (by linarith)
  have E:R1.massnum m i=0:=by simpa [R1.weight,D.ne'] using Z
  fin_cases i
  · exfalso
    simp [R1.massnum] at E <;> first | nlinarith | (rcases E with E|E <;> nlinarith)
  · exfalso
    simp [R1.massnum] at E <;> first | nlinarith | (rcases E with E|E <;> nlinarith)
  · exfalso
    simp [R1.massnum] at E <;> first | nlinarith | (rcases E with E|E <;> nlinarith)
  · exfalso
    simp [R1.massnum] at E <;> first | nlinarith | (rcases E with E|E <;> nlinarith)

#print axioms witness_out
#print axioms cost_pos
#print axioms winner_eq
#print axioms zero_weight_ok
end
end MathProofs.CorrelationGapBlockMinimumGrid.R1Win
