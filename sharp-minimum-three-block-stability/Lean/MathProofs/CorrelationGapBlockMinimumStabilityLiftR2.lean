import MathProofs.CorrelationGapBlockMinimumStabilityCoordR2
import MathProofs.CorrelationGapBlockMinimumStabilityTypesR2
namespace MathProofs.CorrelationGapBlockMinimumGrid.R2Lift
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0

theorem excluded_of_out (m:ℕ)(hm:2≤ m)(x:SortedGrid (3*m+2))(out:∀i,x≠ R2.point m hm i):
    ¬R2Types.excluded m (toTriple x):=by
  intro E
  unfold R2Types.excluded at E
  rcases E with E|E|E|E
  · apply out 0
    apply toTriple_injective (3*m+2)
    simp [R2.point,R2.roots,toTriple_tripleToGrid]
    rcases F:toTriple x with ⟨a,b,c⟩
    simp [F] at E ⊢
    omega
  · apply out 1
    apply toTriple_injective (3*m+2)
    simp [R2.point,R2.roots,toTriple_tripleToGrid]
    rcases F:toTriple x with ⟨a,b,c⟩
    simp [F] at E ⊢
    omega
  · apply out 2
    apply toTriple_injective (3*m+2)
    simp [R2.point,R2.roots,toTriple_tripleToGrid]
    rcases F:toTriple x with ⟨a,b,c⟩
    simp [F] at E ⊢
    omega
  · apply out 3
    apply toTriple_injective (3*m+2)
    simp [R2.point,R2.roots,toTriple_tripleToGrid]
    rcases F:toTriple x with ⟨a,b,c⟩
    simp [F] at E ⊢
    omega

theorem signed_lift (m:ℕ)(hm:9≤ m)(σ:Fin 4  →  ℝ)(beta:ℝ)
    (bound:∀x y z:ℕ,x≤ y  →  y≤ z  →  z≤ 3*m+2  →  ¬R2Types.excluded m (x,y,z)  → 
      1+∑i:Fin 4,σ i*R2Coord.alpha m x y z i ≤ R2Coord.hcoef m*residual (R2.a m) (R2.b m) (R2.c m) (R2.d m) x y z+beta*R2Coord.alpha m x y z 0)
    (v:SortedGrid (3*m+2))(out:∀i,v≠ R2.point m (by omega) i):
    minSignedReward (R2.point m (by omega)) (gridCoordinate (R2.point m (by omega))) σ v≤
      R2Coord.K m*minCost (R2.z m) v+(beta/2)*gridCoordinate (R2.point m (by omega)) v 0:=by
  have Hm:2≤ m:=by omega
  have M:9≤ (m:ℝ):=by exact_mod_cast hm
  have S:=toTriple_sorted v
  have B:=toTriple_le v
  have O:=excluded_of_out m Hm v out
  have W:=bound (toTriple v).1 (toTriple v).2.1 (toTriple v).2.2 S.1 S.2 B.2.2 (by simpa using O)
  unfold minSignedReward
  rw [if_neg (fun E=>E.elim (fun i h=>out i h))]
  simp_rw [R2Coord.coord_actual m Hm,R2Coord.cost_actual m Hm]
  have HL:0 < 3*(m:ℝ)+2:=by linarith
  unfold R2Coord.K
  have E:R2Coord.hcoef m*(3*(m:ℝ)+2)^3/2*
      (residual (R2.a m) (R2.b m) (R2.c m) (R2.d m) (toTriple v).1 (toTriple v).2.1 (toTriple v).2.2/(3*(m:ℝ)+2)^3)=
      R2Coord.hcoef m*residual (R2.a m) (R2.b m) (R2.c m) (R2.d m) (toTriple v).1 (toTriple v).2.1 (toTriple v).2.2/2:=by field_simp [HL.ne'] <;> ring
  rw [E]
  linarith only [W]

#print axioms excluded_of_out
#print axioms signed_lift
end
end MathProofs.CorrelationGapBlockMinimumGrid.R2Lift
