import MathProofs.CorrelationGapBlockGridReduction
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
def GridNonneg (L:ℕ)(a b c d e:ℝ):Prop:=∀i j k:ℕ,i ≤ L→j ≤ L→k ≤ L→0 ≤ poly a b c d e i j k
def ZeroAt (L:ℕ)(a b c d e:ℝ)(i j k:ℕ):Prop:=
  i ≤ L ∧ j ≤ L ∧ k ≤ L ∧ poly a b c d e i j k = 0
def SortedReduced (L i j k:ℕ):Prop:=
  (i = 0 ∧ (j = 0 ∨ k = L)) ∨ (k = L ∧ (j = L ∨ j ≤ i + 1)) ∨ k ≤ i + 1
theorem zero_swap12 {L a b c d e i j k}(H:ZeroAt L a b c d e i j k):
    ZeroAt L a b c d e j i k:=by
  rcases H with ⟨I,J,K,Z⟩
  exact ⟨J,I,K,(poly_swap12 _ _ _ _ _ _ _ _).trans Z⟩
theorem zero_swap23 {L a b c d e i j k}(H:ZeroAt L a b c d e i j k):
    ZeroAt L a b c d e i k j:=by
  rcases H with ⟨I,J,K,Z⟩
  exact ⟨I,K,J,(poly_swap23 _ _ _ _ _ _ _ _).trans Z⟩
theorem zero_interior_nonnegative {L:ℕ}{a b c d e:ℝ}{i j k:ℕ}
    (N:GridNonneg L a b c d e)(H:ZeroAt L a b c d e i j k)
    (hi:0 < i)(hij:i ≤ j)(hj:j < L):0 ≤ 2*c - d + e*k:=by
  rcases H with ⟨I,J,K,Z⟩
  have P:=N (i - 1) (j + 1) k (by omega) (by omega) K
  have S:=spread_diff a b c d e i j k
  rw [Z] at S
  push_cast [Nat.cast_sub (show 1 ≤ i from by omega)] at P
  have F:0 < (j:ℝ)-i + 1:=by exact_mod_cast (show 0 < (j:ℤ)-(i:ℤ)+1 from by omega)
  by_contra hn
  have U:=mul_neg_of_neg_of_pos (lt_of_not_ge hn) F
  linarith only [P,S,U]
theorem zero_separated_nonpositive {L:ℕ}{a b c d e:ℝ}{i j k:ℕ}
    (N:GridNonneg L a b c d e)(H:ZeroAt L a b c d e i j k)
    (hij:i + 2 ≤ j):2*c - d + e*k ≤ 0:=by
  rcases H with ⟨I,J,K,Z⟩
  have P:=N (i + 1) (j - 1) k (by omega) (by omega) K
  have S:=balance_diff a b c d e i j k
  rw [Z] at S
  push_cast [Nat.cast_sub (show 1 ≤ j from by omega)] at P
  have F:0 < (j:ℝ)-i - 1:=by exact_mod_cast (show 0 < (j:ℤ)-(i:ℤ)-1 from by omega)
  by_contra hn
  have U:=mul_neg_of_neg_of_pos (neg_neg_of_pos (lt_of_not_ge hn)) F
  linarith only [P,S,U]
theorem zero_sorted_boundary {L:ℕ}{a b c d e:ℝ}{i j k:ℕ}
    (N:GridNonneg L a b c d e)(H:ZeroAt L a b c d e i j k)
    (A:2*c - d < 0)(B:0 < 2*c - d + e*L)(ij:i ≤ j)(jk:j ≤ k)(bd:i = 0∨k = L):
    SortedReduced L i j k:=by
  rcases bd with hi|hk
  · subst i
    left;refine ⟨rfl,?_⟩
    by_contra hn
    have X:=zero_interior_nonnegative N (zero_swap23 (zero_swap12 H)) (by omega) jk (by have T:=H.2.2.1;omega)
    simp at X
    linarith
  · subst k
    right;left;refine ⟨rfl,?_⟩
    by_cases J:j = L
    · exact Or.inl J
    · right
      by_contra hn
      have X:=zero_separated_nonpositive N H (show i + 2 ≤ j from by omega)
      linarith
theorem zero_boundary_allowed {L:ℕ}{a b c d e:ℝ}
    (N:GridNonneg L a b c d e)(A:2*c - d < 0)(B:0 < 2*c - d + e*L)
    (G:ℕ→Prop)
    (C:∀i j k, i ≤ j→j ≤ k→ZeroAt L a b c d e i j k→SortedReduced L i j k→G i∧G j∧G k)
    {i j k:ℕ}(H:ZeroAt L a b c d e i j k)
    (bd:i = 0∨j = 0∨k = 0∨i = L∨j = L∨k = L):G i∧G j∧G k:=by
  by_cases ij:i ≤ j
  · by_cases jk:j ≤ k
    · exact C i j k ij jk H (zero_sorted_boundary N H A B ij jk (by have I:=H.1;have J:=H.2.1;have K:=H.2.2.1;omega))
    · by_cases ik:i ≤ k
      · have K:=zero_swap23 H
        have D:=C i k j ik (by omega) K (zero_sorted_boundary N K A B ik (by omega) (by have I:=H.1;have J:=H.2.1;have K:=H.2.2.1;omega))
        tauto
      · have K:=zero_swap12 (zero_swap23 H)
        have D:=C k i j (by omega) ij K (zero_sorted_boundary N K A B (by omega) ij (by have I:=H.1;have J:=H.2.1;have K:=H.2.2.1;omega))
        tauto
  · by_cases ik:i ≤ k
    · have K:=zero_swap12 H
      have D:=C j i k (by omega) ik K (zero_sorted_boundary N K A B (by omega) ik (by have I:=H.1;have J:=H.2.1;have K:=H.2.2.1;omega))
      tauto
    · by_cases jk:j ≤ k
      · have K:=zero_swap23 (zero_swap12 H)
        have D:=C j k i jk (by omega) K (zero_sorted_boundary N K A B jk (by omega) (by have I:=H.1;have J:=H.2.1;have K:=H.2.2.1;omega))
        tauto
      · have K:=zero_swap12 (zero_swap23 (zero_swap12 H))
        have D:=C k j i (by omega) (by omega) K (zero_sorted_boundary N K A B (by omega) (by omega) (by have I:=H.1;have J:=H.2.1;have K:=H.2.2.1;omega))
        tauto
theorem spread_many (a b c d e i j k q :ℝ):
    poly a b c d e (i - q) (j + q) k - poly a b c d e i j k=
      (2*c - d + e*k)*q*(j - i + q):=by unfold poly;ring
theorem zero_interior_positive {L:ℕ}{a b c d e:ℝ}
    (N:GridNonneg L a b c d e)(A:2*c - d < 0)(B:0 < 2*c - d + e*L)
    (G:ℕ→Prop)
    (C:∀i j k, i ≤ j→j ≤ k→ZeroAt L a b c d e i j k→SortedReduced L i j k→G i∧G j∧G k)
    (D:∀k:ℕ,G k→2*c - d + e*k ≠ 0)
    {i j k:ℕ}(H:ZeroAt L a b c d e i j k)(hi:0 < i)(ij:i ≤ j)(hj:j < L):
    0 < 2*c - d + e*k:=by
  have E:=zero_interior_nonnegative N H hi ij hj
  by_contra F
  have Z:2*c - d + e*k = 0:=by linarith
  let q:=min i (L - j)
  have Q1:q ≤ i:=min_le_left _ _
  have Q2:q ≤ L - j:=min_le_right _ _
  have K:ZeroAt L a b c d e (i - q) (j + q) k:=by
    rcases H with ⟨I,J,K,Z0⟩
    refine ⟨by omega,by omega,K,?_⟩
    have S:=spread_many a b c d e i j k q
    rw [Z0,Z,zero_mul,zero_mul,sub_zero] at S
    push_cast [Nat.cast_sub Q1]
    exact S
  have Q:q = i∨q = L - j:=by unfold q;exact min_choice _ _
  have X:=zero_boundary_allowed N A B G C K (by omega)
  exact D k X.2.2 Z
theorem all_zero_sorted_reduced {L:ℕ}{a b c d e:ℝ}
    (N:GridNonneg L a b c d e)(A:2*c - d < 0)(B:0 < 2*c - d + e*L)
    (G:ℕ→Prop)
    (C:∀i j k, i ≤ j→j ≤ k→ZeroAt L a b c d e i j k→SortedReduced L i j k→G i∧G j∧G k)
    (D:∀k:ℕ,G k→2*c - d + e*k ≠ 0)
    {i j k:ℕ}(H:ZeroAt L a b c d e i j k)(ij:i ≤ j)(jk:j ≤ k):SortedReduced L i j k:=by
  by_cases bd:i = 0∨k = L
  · exact zero_sorted_boundary N H A B ij jk bd
  · right;right
    by_contra F
    have X:=zero_interior_positive N A B G C D (zero_swap23 H) (by omega) (by omega) (by have T:=H.2.2.1;omega)
    have Y:=zero_separated_nonpositive N (zero_swap23 H) (show i + 2 ≤ k from by omega)
    linarith
#print axioms all_zero_sorted_reduced
end
end MathProofs.CorrelationGapBlockGridReduction
