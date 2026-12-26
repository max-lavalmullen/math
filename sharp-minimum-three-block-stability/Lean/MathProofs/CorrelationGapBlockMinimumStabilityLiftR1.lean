import MathProofs.CorrelationGapBlockMinimumStabilityCoordR1
import MathProofs.CorrelationGapBlockMinimumStabilityTypesR1
namespace MathProofs.CorrelationGapBlockMinimumGrid.R1Lift
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0

theorem excluded_of_out (m:ℕ)(hm:2≤ m)(x:SortedGrid (3*m+1))(out:∀i,x≠ R1.point m hm i):
    ¬R1Types.excluded m (toTriple x):=by
  intro E
  unfold R1Types.excluded at E
  rcases E with E|E|E|E
  · apply out 0
    apply toTriple_injective (3*m+1)
    simp [R1.point,R1.roots,toTriple_tripleToGrid]
    rcases F:toTriple x with ⟨a,b,c⟩
    simp [F] at E ⊢
    omega
  · apply out 1
    apply toTriple_injective (3*m+1)
    simp [R1.point,R1.roots,toTriple_tripleToGrid]
    rcases F:toTriple x with ⟨a,b,c⟩
    simp [F] at E ⊢
    omega
  · apply out 2
    apply toTriple_injective (3*m+1)
    simp [R1.point,R1.roots,toTriple_tripleToGrid]
    rcases F:toTriple x with ⟨a,b,c⟩
    simp [F] at E ⊢
    omega
  · apply out 3
    apply toTriple_injective (3*m+1)
    simp [R1.point,R1.roots,toTriple_tripleToGrid]
    rcases F:toTriple x with ⟨a,b,c⟩
    simp [F] at E ⊢
    omega

theorem signed_lift (m:ℕ)(hm:2≤ m)(σ:Fin 4  →  ℝ)(beta:ℝ)
    (bound:∀x y z:ℕ,x≤ y  →  y≤ z  →  z≤ 3*m+1  →  ¬R1Types.excluded m (x,y,z)  → 
      1+∑i:Fin 4,σ i*R1Coord.alpha m x y z i ≤ R1Coord.hcoef m*residual (R1.a m) (R1.b m) (R1.c m) (R1.d m) x y z+beta*R1Coord.alpha m x y z 0)
    (v:SortedGrid (3*m+1))(out:∀i,v≠ R1.point m (by omega) i):
    minSignedReward (R1.point m (by omega)) (gridCoordinate (R1.point m (by omega))) σ v≤
      R1Coord.K m*minCost (R1.z m) v+(beta/2)*gridCoordinate (R1.point m (by omega)) v 0:=by
  have Hm:2≤ m:=by omega
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  have S:=toTriple_sorted v
  have B:=toTriple_le v
  have O:=excluded_of_out m Hm v out
  have W:=bound (toTriple v).1 (toTriple v).2.1 (toTriple v).2.2 S.1 S.2 B.2.2 (by simpa using O)
  unfold minSignedReward
  rw [if_neg (fun E=>E.elim (fun i h=>out i h))]
  simp_rw [R1Coord.coord_actual m Hm,R1Coord.cost_actual m Hm]
  have HL:0 < 3*(m:ℝ)+1:=by linarith
  unfold R1Coord.K
  have E:R1Coord.hcoef m*(3*(m:ℝ)+1)^3/2*
      (residual (R1.a m) (R1.b m) (R1.c m) (R1.d m) (toTriple v).1 (toTriple v).2.1 (toTriple v).2.2/(3*(m:ℝ)+1)^3)=
      R1Coord.hcoef m*residual (R1.a m) (R1.b m) (R1.c m) (R1.d m) (toTriple v).1 (toTriple v).2.1 (toTriple v).2.2/2:=by field_simp [HL.ne'] <;> ring
  rw [E]
  linarith only [W]

#print axioms excluded_of_out
#print axioms signed_lift
end
end MathProofs.CorrelationGapBlockMinimumGrid.R1Lift
