import MathProofs.CorrelationGapBlockMinimumStabilityCoordR0
import MathProofs.CorrelationGapBlockMinimumStabilityTypesR0
namespace MathProofs.CorrelationGapBlockMinimumGrid.R0Lift
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0

theorem excluded_of_out (m:ℕ)(hm:2≤ m)(x:SortedGrid (3*m+0))(out:∀i,x≠ R0.point m hm i):
    ¬R0Types.excluded m (toTriple x):=by
  intro E
  unfold R0Types.excluded at E
  rcases E with E|E|E|E
  · apply out 0
    apply toTriple_injective (3*m+0)
    simp [R0.point,R0.roots,toTriple_tripleToGrid]
    rcases F:toTriple x with ⟨a,b,c⟩
    simp [F] at E ⊢
    omega
  · apply out 1
    apply toTriple_injective (3*m+0)
    simp [R0.point,R0.roots,toTriple_tripleToGrid]
    rcases F:toTriple x with ⟨a,b,c⟩
    simp [F] at E ⊢
    omega
  · apply out 2
    apply toTriple_injective (3*m+0)
    simp [R0.point,R0.roots,toTriple_tripleToGrid]
    rcases F:toTriple x with ⟨a,b,c⟩
    simp [F] at E ⊢
    omega
  · apply out 3
    apply toTriple_injective (3*m+0)
    simp [R0.point,R0.roots,toTriple_tripleToGrid]
    rcases F:toTriple x with ⟨a,b,c⟩
    simp [F] at E ⊢
    omega

theorem signed_lift (m:ℕ)(hm:3≤ m)(σ:Fin 4  →  ℝ)(beta:ℝ)
    (bound:∀x y z:ℕ,x≤ y  →  y≤ z  →  z≤ 3*m+0  →  ¬R0Types.excluded m (x,y,z)  → 
      1+∑i:Fin 4,σ i*R0Coord.alpha m x y z i ≤ R0Coord.hcoef m*residual (R0.a m) (R0.b m) (R0.c m) (R0.d m) x y z+beta*R0Coord.alpha m x y z 0)
    (v:SortedGrid (3*m+0))(out:∀i,v≠ R0.point m (by omega) i):
    minSignedReward (R0.point m (by omega)) (gridCoordinate (R0.point m (by omega))) σ v≤
      R0Coord.K m*minCost (R0.z m) v+(beta/2)*gridCoordinate (R0.point m (by omega)) v 0:=by
  have Hm:2≤ m:=by omega
  have M:3≤ (m:ℝ):=by exact_mod_cast hm
  have S:=toTriple_sorted v
  have B:=toTriple_le v
  have O:=excluded_of_out m Hm v out
  have W:=bound (toTriple v).1 (toTriple v).2.1 (toTriple v).2.2 S.1 S.2 B.2.2 (by simpa using O)
  unfold minSignedReward
  rw [if_neg (fun E=>E.elim (fun i h=>out i h))]
  simp_rw [R0Coord.coord_actual m Hm,R0Coord.cost_actual m Hm]
  have HL:0 < 3*(m:ℝ)+0:=by linarith
  unfold R0Coord.K
  have E:R0Coord.hcoef m*(3*(m:ℝ)+0)^3/2*
      (residual (R0.a m) (R0.b m) (R0.c m) (R0.d m) (toTriple v).1 (toTriple v).2.1 (toTriple v).2.2/(3*(m:ℝ)+0)^3)=
      R0Coord.hcoef m*residual (R0.a m) (R0.b m) (R0.c m) (R0.d m) (toTriple v).1 (toTriple v).2.1 (toTriple v).2.2/2:=by field_simp [HL.ne'] <;> ring
  rw [E]
  linarith only [W]

#print axioms excluded_of_out
#print axioms signed_lift
end
end MathProofs.CorrelationGapBlockMinimumGrid.R0Lift
