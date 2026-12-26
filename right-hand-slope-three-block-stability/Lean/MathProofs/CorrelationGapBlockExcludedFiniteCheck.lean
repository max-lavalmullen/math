import MathProofs.CorrelationGapBlockExcludedNeighbors
import MathProofs.CorrelationGapBlockGridFiniteCheck
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
def checkPoint (a b c d e:ℤ)(roots:List Triple)(i j k:ℕ):Bool:=
  roots.contains (i,j,k) || decide (0 ≤ intPoly a b c d e i j k)
def excludedFiniteCheck (L:ℕ)(a b c d e:ℤ)(roots:List Triple):Prop:=
  ∀q:Fin (L+1),
    checkPoint a b c d e roots 0 0 q.val=true ∧ checkPoint a b c d e roots 0 q.val L=true ∧ checkPoint a b c d e roots q.val L L=true ∧ checkPoint a b c d e roots q.val q.val L=true ∧ checkPoint a b c d e roots q.val q.val q.val=true ∧ (q.val < L → checkPoint a b c d e roots q.val (q.val+1) L=true ∧ checkPoint a b c d e roots q.val q.val (q.val+1)=true ∧ checkPoint a b c d e roots q.val (q.val+1) (q.val+1)=true)
instance (L:ℕ)(a b c d e:ℤ)(roots:List Triple):Decidable (excludedFiniteCheck L a b c d e roots):=by
  unfold excludedFiniteCheck;infer_instance
theorem checkPoint_valid {a b c d e:ℤ}{roots:List Triple}{i j k:ℕ}(ij:i ≤ j)(jk:j ≤ k)
    (H:checkPoint a b c d e roots i j k=true)(N:¬forbiddenTypes roots (i,j,k)):
    0 ≤ (integerCoeff a b c d e).R i j k:=by
  simp [checkPoint] at H
  rcases H with H|H
  · exact (N (by simpa [forbiddenTypes,sortOfTriple,sort_triple_eq ij jk] using H)).elim
  · rw [←intPoly_cast];exact_mod_cast H
theorem excludedFiniteCheck_grid (L:ℕ)(a b c d e:ℤ)(roots:List Triple)(hs:2*c-d < 0)
    (H:excludedFiniteCheck L a b c d e roots)
    (neighbors:∀i j k:ℕ,i ≤ j → j ≤ k → k ≤ L → ¬forbiddenTypes roots (i,j,k) → nearForbidden L (forbiddenTypes roots) (i,j,k) → 0 ≤ (integerCoeff a b c d e).R i j k):
    ∀i j k:ℕ,i ≤ L → j ≤ L → k ≤ L → ¬forbiddenTypes roots (i,j,k) → 0 ≤ (integerCoeff a b c d e).R i j k:=by
  have P:∀i j k:ℕ,i ≤ j → j ≤ k → checkPoint a b c d e roots i j k=true → ¬forbiddenTypes roots (i,j,k) → 0 ≤ poly a b c d e i j k:=by
    intro i j k ij jk H N
    exact checkPoint_valid ij jk H N
  have E:∀ k ≤ L,
    (¬forbiddenTypes roots (0,0,k) → 0 ≤ poly a b c d e 0 0 k) ∧ (¬forbiddenTypes roots (0,k,L) → 0 ≤ poly a b c d e 0 k L) ∧ (¬forbiddenTypes roots (k,L,L) → 0 ≤ poly a b c d e k L L):=by
    intro k hk
    have V:=H ⟨k,by omega⟩
    refine ⟨?_,?_,?_⟩
    · simpa using P 0 0 k (by omega) (by omega) V.1
    · simpa using P 0 k L (by omega) hk V.2.1
    · exact P k L L hk le_rfl V.2.2.1
  have F:∀i j:ℕ,i ≤ j → j ≤ i+1 → j ≤ L → ¬forbiddenTypes roots (i,j,L) → 0 ≤ poly a b c d e i j L:=by
    intro i j ij ji jL N
    have V:=H ⟨i,by omega⟩
    have C:j=i ∨ j=i+1:=by omega
    rcases C with C|C
    · subst j;exact P i i L le_rfl jL V.2.2.2.1 N
    · subst j;exact P i (i+1) L (by omega) jL (V.2.2.2.2.2 (by change i < L;omega)).1 N
  have G:∀i j k:ℕ,i ≤ j → j ≤ k → k ≤ i+1 → k ≤ L → ¬forbiddenTypes roots (i,j,k) → 0 ≤ poly a b c d e i j k:=by
    intro i j k ij jk ki kL N
    have V:=H ⟨i,by omega⟩
    have C:(j=i ∧ k=i) ∨ (j=i ∧ k=i+1) ∨ (j=i+1 ∧ k=i+1):=by omega
    rcases C with ⟨J,K⟩|⟨J,K⟩|⟨J,K⟩
    · subst j;subst k;exact P i i i le_rfl le_rfl V.2.2.2.2.1 N
    · subst j;subst k;exact P i i (i+1) le_rfl (by omega) (V.2.2.2.2.2 (by change i < L;omega)).2.1 N
    · subst j;subst k;exact P i (i+1) (i+1) (by omega) le_rfl (V.2.2.2.2.2 (by change i < L;omega)).2.2 N
  intro i j k hi hj hk N
  exact grid_reduction_excluding (forbiddenTypes_sym roots) (by exact_mod_cast hs) E F G neighbors (i,j,k) (mem_grid.mpr ⟨hi,hj,hk⟩) N
#print axioms excludedFiniteCheck_grid
end
end MathProofs.CorrelationGapBlockGridReduction
