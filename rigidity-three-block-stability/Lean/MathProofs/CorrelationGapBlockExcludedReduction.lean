import MathProofs.CorrelationGapBlockGridReduction
import Mathlib.Data.Nat.Dist
namespace MathProofs.CorrelationGapBlockGridReduction
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def tripleSumNat (x:Triple):ℕ:=x.1 + x.2.1 + x.2.2
def tripleDist (x y:Triple):ℕ:=Nat.dist x.1 y.1 + Nat.dist x.2.1 y.2.1 + Nat.dist x.2.2 y.2.2
def nearForbidden (L:ℕ)(F:Triple→Prop)(x:Triple):Prop:=
  ∃y∈grid L,F y∧tripleSumNat x = tripleSumNat y∧tripleDist x y = 2
structure SymForbidden (F:Triple→Prop):Prop where
  swap12 : ∀i j k,F (i,j,k)↔F (j,i,k)
  swap23 : ∀i j k,F (i,j,k)↔F (i,k,j)
theorem near_swap12 {L:ℕ}{F:Triple→Prop}(S:SymForbidden F){i j k:ℕ}
    (N:nearForbidden L F (j,i,k)):nearForbidden L F (i,j,k):=by
  obtain ⟨⟨a,b,c⟩,Y,H,E,D⟩:=N
  have B:=mem_grid.mp Y
  refine ⟨(b,a,c),mem_grid.mpr (by omega),(S.swap12 a b c).mp H,?_,?_⟩
  · simp [tripleSumNat] at E ⊢;omega
  · simp [tripleDist,add_comm,add_left_comm,add_assoc] at D ⊢
    exact D
theorem near_swap23 {L:ℕ}{F:Triple→Prop}(S:SymForbidden F){i j k:ℕ}
    (N:nearForbidden L F (i,k,j)):nearForbidden L F (i,j,k):=by
  obtain ⟨⟨a,b,c⟩,Y,H,E,D⟩:=N
  have B:=mem_grid.mp Y
  refine ⟨(a,c,b),mem_grid.mpr (by omega),(S.swap23 a b c).mp H,?_,?_⟩
  · simp [tripleSumNat] at E ⊢;omega
  · simp [tripleDist,add_comm,add_left_comm,add_assoc] at D ⊢
    exact D

def allowedGrid (L:ℕ)(F:Triple→Prop)[DecidablePred F]:Finset Triple:=(grid L).filter (fun x=>¬ F x)
def ExBest (L:ℕ)(F:Triple→Prop)(a b c d e:ℝ)(x:Triple):Prop:=
  (x∈grid L∧¬F x) ∧
  (∀y∈grid L,¬F y→val a b c d e x ≤ val a b c d e y) ∧
  ∀y∈grid L,¬F y→val a b c d e y = val a b c d e x→dispersion y ≤ dispersion x
theorem excluded_best (L:ℕ)(F:Triple→Prop)(a b c d e:ℝ)(x:Triple)(hx:x∈grid L)(hF:¬F x):
    ∃y,ExBest L F a b c d e y:=by
  classical
  let allowed:=allowedGrid L F
  have hn:allowed.Nonempty:=⟨x,Finset.mem_filter.mpr ⟨hx,hF⟩⟩
  obtain ⟨y,hy,hmin⟩:=Finset.exists_min_image allowed (val a b c d e) hn
  let s:=allowed.filter (fun z=>val a b c d e z = val a b c d e y)
  have hs:s.Nonempty:=⟨y,by simp [s,hy]⟩
  obtain ⟨z,hz,hmax⟩:=Finset.exists_max_image s dispersion hs
  have H:=Finset.mem_filter.mp hz
  have R:=Finset.mem_filter.mp H.1
  refine ⟨z,⟨R.1,R.2⟩,?_,?_⟩
  · intro w hw hF';rw [H.2];exact hmin w (Finset.mem_filter.mpr ⟨hw,hF'⟩)
  · intro w hw hF' E
    apply hmax
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_filter.mpr ⟨hw,hF'⟩,E.trans H.2⟩
theorem exbest_swap12 {L F a b c d e i j k}(S:SymForbidden F)(H:ExBest L F a b c d e (i,j,k)):
    ExBest L F a b c d e (j,i,k):=by
  obtain ⟨⟨G,N⟩,M,D⟩:=H
  have B:=mem_grid.mp G
  have E:val a b c d e (j,i,k)=val a b c d e (i,j,k):=poly_swap12 _ _ _ _ _ _ _ _
  refine ⟨⟨mem_grid.mpr (by omega),fun K=>N ((S.swap12 i j k).mpr K)⟩,?_,?_⟩
  · intro y hy n;rw [E];exact M y hy n
  · intro y hy n he;rw [E] at he
    simpa [dispersion,add_comm,add_left_comm,add_assoc] using D y hy n he
theorem exbest_swap23 {L F a b c d e i j k}(S:SymForbidden F)(H:ExBest L F a b c d e (i,j,k)):
    ExBest L F a b c d e (i,k,j):=by
  obtain ⟨⟨G,N⟩,M,D⟩:=H
  have B:=mem_grid.mp G
  have E:val a b c d e (i,k,j)=val a b c d e (i,j,k):=poly_swap23 _ _ _ _ _ _ _ _
  refine ⟨⟨mem_grid.mpr (by omega),fun K=>N ((S.swap23 i j k).mpr K)⟩,?_,?_⟩
  · intro y hy n;rw [E];exact M y hy n
  · intro y hy n he;rw [E] at he
    simpa [dispersion,add_comm,add_left_comm,add_assoc] using D y hy n he
theorem exbest_sorted {L F a b c d e}(S:SymForbidden F)(x:Triple)(hx:x∈grid L)(hF:¬F x):
    ∃i j k:ℕ,i ≤ j∧j ≤ k∧ExBest L F a b c d e (i,j,k):=by
  obtain ⟨⟨i,j,k⟩,H⟩:=excluded_best L F a b c d e x hx hF
  by_cases ij:i ≤ j
  · by_cases jk:j ≤ k
    · exact ⟨i,j,k,ij,jk,H⟩
    · by_cases ik:i ≤ k
      · exact ⟨i,k,j,ik,by omega,exbest_swap23 S H⟩
      · exact ⟨k,i,j,by omega,ij,exbest_swap12 S (exbest_swap23 S H)⟩
  · by_cases ik:i ≤ k
    · exact ⟨j,i,k,by omega,ik,exbest_swap12 S H⟩
    · by_cases jk:j ≤ k
      · exact ⟨j,k,i,jk,by omega,exbest_swap23 S (exbest_swap12 S H)⟩
      · exact ⟨k,j,i,by omega,by omega,exbest_swap12 S (exbest_swap23 S (exbest_swap12 S H))⟩
theorem excluded_spread_allowed {L:ℕ}{F:Triple→Prop}{i j k:ℕ}
    (H:¬nearForbidden L F (i,j,k))(hi:0 < i)(hij:i ≤ j)(hj:j < L)(hk:k ≤ L):
    ¬F (i - 1,j + 1,k):=by
  intro E;apply H
  refine ⟨(i - 1,j + 1,k),mem_grid.mpr (by omega),E,?_,?_⟩
  · unfold tripleSumNat;simp;omega
  · unfold tripleDist Nat.dist;simp;omega
theorem excluded_balance_allowed {L:ℕ}{F:Triple→Prop}{i j k:ℕ}
    (H:¬nearForbidden L F (i,j,k))(hij:i + 2 ≤ j)(hj:j ≤ L)(hk:k ≤ L):
    ¬F (i + 1,j - 1,k):=by
  intro E;apply H
  refine ⟨(i + 1,j - 1,k),mem_grid.mpr (by omega),E,?_,?_⟩
  · unfold tripleSumNat;simp;omega
  · unfold tripleDist Nat.dist;simp;omega
theorem excluded_pair_positive {L:ℕ}{F:Triple→Prop}{a b c d e:ℝ}{i j k:ℕ}
    (H:ExBest L F a b c d e (i,j,k))(N:¬nearForbidden L F (i,j,k))
    (hi:0 < i)(hij:i ≤ j)(hj:j < L):
    0 < 2*c - d + e*k:=by
  by_contra hn
  have hn':2*c - d + e*k ≤ 0:=le_of_not_gt hn
  have hg:=mem_grid.mp H.1.1
  let y:Triple:=(i - 1,j + 1,k)
  have hy:y∈grid L:=mem_grid.mpr (by omega)
  have hF:¬F y:=excluded_spread_allowed N hi hij hj hg.2.2
  have hd: val a b c d e y - val a b c d e (i,j,k) =
      (2*c - d + e*k)*((j:ℝ)-i + 1) := by
    unfold y val
    push_cast [Nat.cast_sub (show 1 ≤ i from by omega)]
    exact spread_diff a b c d e i j k
  have hp:0 ≤ (j:ℝ)-i + 1:=by exact_mod_cast (show 0 ≤ (j:ℤ)-(i:ℤ)+1 from by omega)
  have hle:=mul_nonpos_of_nonpos_of_nonneg hn' hp
  have he:val a b c d e y = val a b c d e (i,j,k):=by linarith only [hd,hle,H.2.1 y hy hF]
  have D:=H.2.2 y hy hF he
  unfold y dispersion at D
  have I:(i - 1)^2 + 2*i = i^2 + 1:=by
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega: i ≠ 0)
    simp;ring
  nlinarith only [I,D,hij]
theorem excluded_pair_adjacent {L:ℕ}{F:Triple→Prop}{a b c d e:ℝ}{i j k:ℕ}
    (H:ExBest L F a b c d e (i,j,k))(N:¬nearForbidden L F (i,j,k))
    (hi:0 < i)(hij:i ≤ j)(hj:j < L):j ≤ i + 1:=by
  by_contra hn
  have T:i + 2 ≤ j:=by omega
  have hg:=mem_grid.mp H.1.1
  let y:Triple:=(i + 1,j - 1,k)
  have hy:y∈grid L:=mem_grid.mpr (by omega)
  have hf:¬F y:=excluded_balance_allowed N T hg.2.1 hg.2.2
  have D:=excluded_pair_positive H N hi hij hj
  have hd:val a b c d e y - val a b c d e (i,j,k)=
      -(2*c - d + e*k)*((j:ℝ)-i - 1):=by
    unfold y val
    push_cast [Nat.cast_sub (show 1 ≤ j from by omega)]
    exact balance_diff a b c d e i j k
  have hp:0 < (j:ℝ)-i - 1:=by
    have E:(i:ℝ)+2 ≤ j:=by exact_mod_cast T
    linarith
  have hh:=mul_neg_of_neg_of_pos (neg_neg_of_pos D) hp
  linarith only [hd,hh,H.2.1 y hy hf]
theorem grid_reduction_excluding {L:ℕ}{F:Triple→Prop}{a b c d e:ℝ}
    (S:SymForbidden F)(hz:2*c - d < 0)
    (edges:∀ k ≤ L,
      (¬F (0,0,k)→0 ≤ poly a b c d e 0 0 k)∧
      (¬F (0,k,L)→0 ≤ poly a b c d e 0 k L)∧
      (¬F (k,L,L)→0 ≤ poly a b c d e k L L))
    (full:∀i j:ℕ,i ≤ j→j ≤ i + 1→j ≤ L→¬F (i,j,L)→0 ≤ poly a b c d e i j L)
    (balanced:∀i j k:ℕ,i ≤ j→j ≤ k→k ≤ i + 1→k ≤ L→¬F (i,j,k)→0 ≤ poly a b c d e i j k)
    (neighbors:∀i j k:ℕ,i ≤ j→j ≤ k→k ≤ L→¬F (i,j,k)→nearForbidden L F (i,j,k)→0 ≤ poly a b c d e i j k)
    (x:Triple)(hx:x∈grid L)(hF:¬F x):0 ≤ val a b c d e x:=by
  have B := @exbest_sorted L F a b c d e S x hx hF
  obtain ⟨i,j,k,ij,jk,H⟩ := B
  have hm:=mem_grid.mp H.1.1
  suffices hh:0 ≤ poly a b c d e i j k by exact le_trans hh (H.2.1 x hx hF)
  by_cases near:nearForbidden L F (i,j,k)
  · exact neighbors i j k ij jk hm.2.2 H.1.2 near
  by_cases hi:i = 0
  · subst i
    by_cases hj:j = 0
    · subst j;simpa using (edges k hm.2.2).1 H.1.2
    · by_cases hk:k = L
      · subst k;simpa using (edges j hm.2.1).2.1 H.1.2
      · have N:¬nearForbidden L F (j,k,0):=fun h=>near (near_swap12 S (near_swap23 S h))
        have P:=excluded_pair_positive (exbest_swap23 S (exbest_swap12 S H)) N
          (show 0 < j from by omega) jk (show k < L from by omega)
        simp at P;linarith
  · by_cases hk:k = L
    · subst k
      by_cases hj:j = L
      · subst j;exact (edges i hm.1).2.2 H.1.2
      · exact full i j ij (excluded_pair_adjacent H near (by omega) ij (by omega)) hm.2.1 H.1.2
    · have N:¬nearForbidden L F (i,k,j):=fun h=>near (near_swap23 S h)
      exact balanced i j k ij jk (excluded_pair_adjacent (exbest_swap23 S H) N (by omega) (by omega) (by omega)) hm.2.2 H.1.2
#print axioms grid_reduction_excluding
end
end MathProofs.CorrelationGapBlockGridReduction
