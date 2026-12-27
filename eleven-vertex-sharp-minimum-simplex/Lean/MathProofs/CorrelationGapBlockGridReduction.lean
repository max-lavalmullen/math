import MathProofs.CorrelationGapBlockThreeExactOptimum
namespace MathProofs.CorrelationGapBlockGridReduction
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def poly (a b c d e : ℝ) (i j k : ℝ) : ℝ :=
  a+b*(i+j+k)+c*(i^2+j^2+k^2)+d*(i*j+j*k+k*i)-e*i*j*k

theorem poly_swap12 (a b c d e i j k : ℝ) :
    poly a b c d e i j k=poly a b c d e j i k := by unfold poly; ring
theorem poly_swap23 (a b c d e i j k : ℝ) :
    poly a b c d e i j k=poly a b c d e i k j := by unfold poly; ring

theorem spread_diff (a b c d e i j k : ℝ) :
    poly a b c d e (i-1) (j+1) k-poly a b c d e i j k =
    (2*c-d+e*k)*(j-i+1) := by unfold poly;ring

theorem balance_diff (a b c d e i j k : ℝ) :
    poly a b c d e (i+1) (j-1) k-poly a b c d e i j k =
    -(2*c-d+e*k)*(j-i-1) := by unfold poly;ring

abbrev Triple := ℕ × ℕ × ℕ
def grid (L : ℕ) : Finset Triple := range (L+1) ×ˢ (range (L+1) ×ˢ range (L+1))
def val (a b c d e : ℝ) (x : Triple) := poly a b c d e x.1 x.2.1 x.2.2
def dispersion (x : Triple) : ℕ := x.1^2+x.2.1^2+x.2.2^2

theorem mem_grid {L i j k : ℕ} : (i,j,k) ∈ grid L ↔ i ≤ L ∧ j ≤ L ∧ k ≤ L := by
  simp [grid,Finset.mem_product]; omega

theorem min_max_spread (L : ℕ) (a b c d e : ℝ) :
    ∃ x ∈ grid L, (∀ y ∈ grid L,val a b c d e x ≤ val a b c d e y) ∧
        ∀ y ∈ grid L,val a b c d e y=val a b c d e x → dispersion y ≤ dispersion x := by
  classical
  have hn : (grid L).Nonempty := ⟨(0,0,0),mem_grid.mpr (by omega)⟩
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image (grid L) (val a b c d e) hn
  let s := (grid L).filter (fun y=> val a b c d e y=val a b c d e x)
  have hs : s.Nonempty := ⟨x,by simp [s,hx]⟩
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image s dispersion hs
  have hz' := Finset.mem_filter.mp hz
  refine ⟨z,hz'.1,?_,?_⟩
  · intro y hy
    rw [hz'.2]
    exact hmin y hy
  · intro y hy he
    apply hmax
    apply Finset.mem_filter.mpr
    exact ⟨hy,he.trans hz'.2⟩

def IsBest (L : ℕ) (a b c d e : ℝ) (x : Triple) : Prop :=
  x ∈ grid L ∧ (∀ y ∈ grid L,val a b c d e x ≤ val a b c d e y) ∧
        ∀ y ∈ grid L,val a b c d e y=val a b c d e x → dispersion y ≤ dispersion x

theorem best_sw12 {L a b c d e i j k} (H:IsBest L a b c d e (i,j,k)) :
    IsBest L a b c d e (j,i,k) := by
  rcases H with ⟨hm,hmin,hmax⟩
  have hg:=mem_grid.mp hm
  have E:val a b c d e (j,i,k)=val a b c d e (i,j,k):=poly_swap12 _ _ _ _ _ _ _ _
  refine ⟨mem_grid.mpr (by omega),?_,?_⟩
  · intro y hy;rw [E];exact hmin y hy
  · intro y hy he
    rw [E] at he
    have H:=hmax y hy he
    simpa [dispersion,add_comm,add_left_comm,add_assoc] using H

theorem best_sw23 {L a b c d e i j k} (H:IsBest L a b c d e (i,j,k)) :
    IsBest L a b c d e (i,k,j) := by
  rcases H with ⟨hm,hmin,hmax⟩
  have hg:=mem_grid.mp hm
  have E:val a b c d e (i,k,j)=val a b c d e (i,j,k):=poly_swap23 _ _ _ _ _ _ _ _
  refine ⟨mem_grid.mpr (by omega),?_,?_⟩
  · intro y hy;rw [E];exact hmin y hy
  · intro y hy he
    rw [E] at he
    have H:=hmax y hy he
    simpa [dispersion,add_comm,add_left_comm,add_assoc] using H

theorem best_sorted (L : ℕ) (a b c d e : ℝ) :
    ∃ i j k : ℕ,i ≤ j ∧ j ≤ k ∧ IsBest L a b c d e (i,j,k) := by
  obtain ⟨⟨i,j,k⟩,hm,hmin,hmax⟩:=min_max_spread L a b c d e
  have H:IsBest L a b c d e (i,j,k):=⟨hm,hmin,hmax⟩
  by_cases hij:i ≤ j
  · by_cases hjk:j ≤ k
    · exact ⟨i,j,k,hij,hjk,H⟩
    · by_cases hik:i ≤ k
      · exact ⟨i,k,j,hik,by omega,best_sw23 H⟩
      · exact ⟨k,i,j,by omega,hij,best_sw12 (best_sw23 H)⟩
  · by_cases hik:i ≤ k
    · exact ⟨j,i,k,by omega,hik,best_sw12 H⟩
    · by_cases hjk:j ≤ k
      · exact ⟨j,k,i,hjk,by omega,best_sw23 (best_sw12 H)⟩
      · exact ⟨k,j,i,by omega,by omega,best_sw12 (best_sw23 (best_sw12 H))⟩

theorem interior_pair_positive {L : ℕ}{a b c d e : ℝ}{i j k : ℕ}
    (H:IsBest L a b c d e (i,j,k))(hi:0 < i)(hij:i ≤ j)(hj:j < L) :
    0 < 2*c-d+e*k := by
  by_contra hn
  have hn':2*c-d+e*k ≤ 0:=le_of_not_gt hn
  have hg:=mem_grid.mp H.1
  let y:Triple:=(i-1,j+1,k)
  have hy:y∈grid L:=mem_grid.mpr (by omega)
  have hd: val a b c d e y-val a b c d e (i,j,k) =
      (2*c-d+e*k)*((j:ℝ)-i+1) := by
    unfold y val
    push_cast [Nat.cast_sub (show 1 ≤ i from by omega)]
    exact spread_diff a b c d e i j k
  have hp:0 ≤ (j:ℝ)-i+1:=by exact_mod_cast (show 0 ≤ (j:ℤ)-(i:ℤ)+1 from by omega)
  have hle:=mul_nonpos_of_nonpos_of_nonneg hn' hp
  have he:val a b c d e y=val a b c d e (i,j,k):=by linarith only [hd,hle,H.2.1 y hy]
  have D:=H.2.2 y hy he
  unfold y dispersion at D
  have I:(i-1)^2+2*i=i^2+1:=by
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega: i≠0)
    simp;ring
  nlinarith only [I,D,hij]

theorem separated_pair_nonpositive {L : ℕ}{a b c d e : ℝ}{i j k : ℕ}
    (H:IsBest L a b c d e (i,j,k))(hij:i+2 ≤ j) :
    2*c-d+e*k ≤ 0 := by
  by_contra hn
  have hg:=mem_grid.mp H.1
  let y:Triple:=(i+1,j-1,k)
  have hy:y∈grid L:=mem_grid.mpr (by omega)
  have hd:val a b c d e y-val a b c d e (i,j,k)=
      -(2*c-d+e*k)*((j:ℝ)-i-1) := by
    unfold y val
    push_cast [Nat.cast_sub (show 1 ≤ j from by omega)]
    exact balance_diff a b c d e i j k
  have hp:0 < (j:ℝ)-i-1:=by
    have E: (i:ℝ)+2 ≤ j:=by exact_mod_cast hij
    linarith
  have hh:-(2*c-d+e*k) < 0:=by linarith
  have hh':-(2*c-d+e*k)*((j:ℝ)-i-1) < 0:=mul_neg_of_neg_of_pos hh hp
  linarith only [hd,hh',H.2.1 y hy]

theorem interior_adjacent {L : ℕ}{a b c d e : ℝ}{i j k : ℕ}
    (H:IsBest L a b c d e (i,j,k))(hi:0 < i)(hij:i ≤ j)(hj:j < L) :
    j ≤ i+1 := by
  by_contra hn
  have D:=separated_pair_nonpositive H (show i+2 ≤ j from by omega)
  linarith only [interior_pair_positive H hi hij hj,D]

theorem grid_reduction {L : ℕ}{a b c d e : ℝ}
    (hz:2*c-d < 0)
    (edges:∀ k ≤ L,0 ≤ poly a b c d e 0 0 k ∧ 0 ≤ poly a b c d e 0 L k ∧ 0 ≤ poly a b c d e L L k)
    (full:∀ i j:ℕ,i ≤ j → j ≤ i+1 → j ≤ L → 0 ≤ poly a b c d e i j L)
    (balanced:∀ i j k:ℕ,i ≤ j → j ≤ k → k ≤ i+1 → k ≤ L → 0 ≤ poly a b c d e i j k) :
    ∀ x∈grid L,0 ≤ val a b c d e x := by
  obtain ⟨i,j,k,hij,hjk,H⟩:=best_sorted L a b c d e
  have hm:=mem_grid.mp H.1
  suffices hh:0 ≤ poly a b c d e i j k by
    intro x hx
    exact le_trans hh (H.2.1 x hx)
  by_cases hi:i=0
  · subst i
    by_cases hj:j=0
    · subst j
      simpa using (edges k hm.2.2).1
    · by_cases hk:k=L
      · subst k
        rw [poly_swap23]
        simpa using (edges j hm.2.1).2.1
      · have P:=interior_pair_positive (best_sw23 (best_sw12 H))
          (show 0 < j from by omega) hjk (show k < L from by omega)
        simp at P
        linarith
  · by_cases hk:k=L
    · subst k
      by_cases hj:j=L
      · subst j
        rw [poly_swap12,poly_swap23]
        exact (edges i hm.1).2.2
      · apply full i j hij _ hm.2.1
        exact interior_adjacent H (by omega) hij (by omega)
    · apply balanced i j k hij hjk _ hm.2.2
      exact interior_adjacent (best_sw23 H) (by omega) (by omega) (by omega)

#print axioms grid_reduction
end
end MathProofs.CorrelationGapBlockGridReduction
