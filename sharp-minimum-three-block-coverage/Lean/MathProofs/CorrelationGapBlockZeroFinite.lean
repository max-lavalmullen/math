import MathProofs.CorrelationGapBlockGridFiniteCheck
import MathProofs.CorrelationGapBlockZeroReduction
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 128
def rootCoordinates (roots:List Triple):List ℕ:=roots.flatMap (fun x=>[x.1,x.2.1,x.2.2])
def zeroCheck (L:ℕ)(a b c d e:ℤ)(roots:List Triple):Prop:=
  0 < 2*c-d+e*L ∧ ((rootCoordinates roots).all (fun t=>decide (2*c-d+e*t ≠ 0)) = true) ∧ ∀ q:Fin (L+1),
    (intPoly a b c d e 0 0 q.val = 0 → roots.contains (0,0,q.val) = true) ∧ (intPoly a b c d e 0 q.val L = 0 → roots.contains (0,q.val,L) = true) ∧ (intPoly a b c d e q.val L L = 0 → roots.contains (q.val,L,L) = true) ∧ (intPoly a b c d e q.val q.val L = 0 → roots.contains (q.val,q.val,L) = true) ∧ (intPoly a b c d e q.val q.val q.val = 0 → roots.contains (q.val,q.val,q.val) = true) ∧ (q.val < L → (intPoly a b c d e q.val (q.val+1) L = 0 → roots.contains (q.val,q.val+1,L) = true) ∧ (intPoly a b c d e q.val q.val (q.val+1) = 0 → roots.contains (q.val,q.val,q.val+1) = true) ∧ (intPoly a b c d e q.val (q.val+1) (q.val+1) = 0 → roots.contains (q.val,q.val+1,q.val+1) = true))
instance (L:ℕ)(a b c d e:ℤ)(roots:List Triple):Decidable (zeroCheck L a b c d e roots):=by
  unfold zeroCheck;infer_instance
theorem reduced_zero_list {L:ℕ}{a b c d e:ℤ}{roots:List Triple}
    (H:zeroCheck L a b c d e roots)(i j k:ℕ)(ij:i ≤ j)(jk:j ≤ k)
    (Z:ZeroAt L a b c d e i j k)(R:SortedReduced L i j k):(i,j,k) ∈ roots:=by
  unfold zeroCheck at H
  simp only [List.contains_iff_mem] at H
  rcases Z with ⟨I,J,K,Z⟩
  have E:intPoly a b c d e i j k = 0:=by
    have V:=intPoly_cast a b c d e i j k
    unfold integerCoeff Coeff.R at V
    rw [Z] at V
    exact_mod_cast V
  rcases R with ⟨A,B|B⟩|⟨A,B|B⟩|R
  · subst i;subst j
    exact (H.2.2 ⟨k,by omega⟩).1 E
  · subst i;subst k
    exact (H.2.2 ⟨j,by omega⟩).2.1 E
  · subst j;subst k
    exact (H.2.2 ⟨i,by omega⟩).2.2.1 E
  · subst k
    have T:j = i ∨ j = i+1:=by omega
    rcases T with T|T
    · subst j;exact (H.2.2 ⟨i,by omega⟩).2.2.2.1 E
    · subst j;exact ((H.2.2 ⟨i,by omega⟩).2.2.2.2.2 (by change i < L;omega)).1 E
  · have T:(j = i ∧ k = i) ∨ (j = i ∧ k = i+1) ∨ (j = i+1 ∧ k = i+1):=by omega
    rcases T with ⟨J',K'⟩|⟨J',K'⟩|⟨J',K'⟩
    · subst j;subst k;exact (H.2.2 ⟨i,by omega⟩).2.2.2.2.1 E
    · subst j;subst k;exact ((H.2.2 ⟨i,by omega⟩).2.2.2.2.2 (by change i < L;omega)).2.1 E
    · subst j;subst k;exact ((H.2.2 ⟨i,by omega⟩).2.2.2.2.2 (by change i < L;omega)).2.2 E
theorem finite_zero_list {L:ℕ}{a b c d e:ℤ}{roots:List Triple}
    (hs:2*c-d < 0)(H:finiteCheck L a b c d e)(K:zeroCheck L a b c d e roots)
    (i j k:ℕ)(ij:i ≤ j)(jk:j ≤ k)(Z:ZeroAt L a b c d e i j k):(i,j,k) ∈ roots:=by
  let G:ℕ → Prop:=fun t=>t ∈ rootCoordinates roots
  have C:∀i j k,i ≤ j → j ≤ k → ZeroAt L a b c d e i j k → SortedReduced L i j k → G i ∧ G j ∧ G k:=by
    intro i j k ij jk Z R
    have V:=reduced_zero_list K i j k ij jk Z R
    simp only [G,rootCoordinates,List.mem_flatMap]
    exact ⟨⟨(i,j,k),V,by simp⟩,⟨(i,j,k),V,by simp⟩,⟨(i,j,k),V,by simp⟩⟩
  have D:∀t:ℕ,G t → 2*(c:ℝ)-d+e*t ≠ 0:=by
    intro t ht
    have V:2*c-d+e*t ≠ 0:=of_decide_eq_true (List.all_eq_true.mp K.2.1 t ht)
    exact_mod_cast V
  have A:2*(c:ℝ)-d < 0:=by exact_mod_cast hs
  have B:0 < 2*(c:ℝ)-d+e*L:=by exact_mod_cast K.1
  have N:GridNonneg L a b c d e:=finiteCheck_grid L a b c d e hs H
  exact reduced_zero_list K i j k ij jk Z (all_zero_sorted_reduced N A B G C D Z ij jk)
#print axioms finite_zero_list
end
end MathProofs.CorrelationGapBlockGridReduction
