import MathProofs.OrderValueIndex
import MathProofs.OrderValuePositions

namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

inductive Tree where
  | terminal (v : ℝ)
  | choice (left right : Tree)
  | sample (n : ℕ) (p : Fin n→ℝ) (nonneg : ∀ i,0≤p i)
      (mass : (∑ i,p i)=1) (next : Fin n→Tree)

def value : Tree→ℝ
  | .terminal v => v
  | .choice l r => max (value l) (value r)
  | .sample _ p _ _ f => ∑ i,p i*value (f i)

inductive PolicyValue : Tree→ℝ→Prop where
  | terminal (v : ℝ) : PolicyValue (.terminal v) v
  | left {l r : Tree} {v : ℝ} (h : PolicyValue l v) :
      PolicyValue (.choice l r) v
  | right {l r : Tree} {v : ℝ} (h : PolicyValue r v) :
      PolicyValue (.choice l r) v
  | sample {n : ℕ} {p : Fin n→ℝ} {hp : ∀ i,0≤p i} {hm : (∑ i,p i)=1}
      {f : Fin n→Tree} {v : Fin n→ℝ} (h : ∀ i,PolicyValue (f i) (v i)) :
      PolicyValue (.sample n p hp hm f) (∑ i,p i*v i)

theorem value_dominates {T : Tree} {v : ℝ} (h : PolicyValue T v) : v≤value T := by
  induction h with
  | terminal => exact le_rfl
  | left h IH => exact IH.trans (le_max_left _ _)
  | right h IH => exact IH.trans (le_max_right _ _)
  | @sample n p hp hm f y h IH =>
      simp only [value]
      exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (IH i) (hp i)

theorem value_attained (T : Tree) : PolicyValue T (value T) := by
  classical
  induction T with
  | terminal v => exact .terminal v
  | choice l r hl hr =>
      rw [value]
      rcases le_total (value l) (value r) with H|H
      · rw [max_eq_right H]; exact .right hr
      · rw [max_eq_left H]; exact .left hl
  | sample n p hn hm f h =>
      rw [value]
      exact .sample h

def tailTree {n : ℕ} (X : Law n) (t : ℝ) : Tree :=
  .sample n X.p X.pp X.mass (fun i=>.choice (.terminal (X.x i)) (.terminal t))

theorem tailTree_value {n : ℕ} (X : Law n) (t : ℝ) :
    value (tailTree X t)=stop X t := rfl

def binary (p : ℝ) (hp : 0≤p) (h1 : p≤1) (left right : Tree) : Tree :=
  .sample 2 (Fin.cases p (fun _=>1-p))
    (Fin.cases hp (fun _=>sub_nonneg.mpr h1))
    (by rw [Fin.sum_univ_two]; change p+(1-p)=1; ring)
    (Fin.cases left (fun _=>right))

theorem binary_value (p : ℝ) (hp : 0≤p) (h1 : p≤1) (left right : Tree) :
    value (binary p hp h1 left right)=p*value left+(1-p)*value right := by
  unfold binary
  rw [value,Fin.sum_univ_two]
  rfl

def suffixTree {n : ℕ} (X : Law n) (a : ℝ) : ℕ→Tree
  | 0 => tailTree X 0
  | r+1 => binary (1/((r+2:ℕ):ℝ)) (by positivity) (by
       apply (div_le_one (by positivity)).mpr
       exact_mod_cast (show 1≤r+2 by omega))
       (tailTree X a) (.choice (.terminal a) (suffixTree X a r))

theorem suffixTree_value {n : ℕ} (X : Law n) (a : ℝ) (r : ℕ) :
    value (suffixTree X a r)=suffix X a r := by
  induction r with
  | zero =>
      rw [suffixTree,tailTree_value,suffix]
      unfold stop mu
      exact sum_congr rfl fun i _=>by rw [max_eq_left (X.xp i)]
  | succ r IH =>
      rw [suffixTree,binary_value,tailTree_value]
      simp only [value,IH,suffix]
      have h : ((r+2:ℕ):ℝ)≠0 := by positivity
      field_simp [h] <;> push_cast <;> ring_nf <;> simp

def revealedSuffixTree {n : ℕ} (X : Law n) (a b : ℝ) (r : ℕ) : Tree :=
  match r with
  | 0 => .choice (.terminal b) (tailTree X 0)
  | k+1 => binary (1/((k+2:ℕ):ℝ)) (by positivity) (by
       apply (div_le_one (by positivity)).mpr
       exact_mod_cast (show 1≤k+2 by omega))
       (.choice (.terminal b) (.choice (.terminal a) (tailTree X 0)))
       (.choice (.terminal b) (tailTree X a))

theorem revealedSuffixTree_value {n : ℕ} (X : Law n) (a b : ℝ) (r : ℕ) :
    value (revealedSuffixTree X a b r)=revealTerm X a b r/((r+1:ℕ):ℝ) := by
  have H0 : value (tailTree X 0)=mu X := suffixTree_value X a 0
  cases r with
  | zero =>
      simp only [revealedSuffixTree,value,H0,revealTerm,if_true,Nat.zero_add,Nat.cast_one,div_one]
  | succ k =>
      rw [revealedSuffixTree,binary_value]
      simp only [value,H0,tailTree_value,revealTerm,Nat.succ_ne_zero,if_false,yLow,yHigh]
      have h : ((k+2:ℕ):ℝ)≠0 := by positivity
      field_simp [h]
      push_cast
      ring

def rWeight (m : ℕ) (i : Fin (m+1)) : ℝ := 2*((i.val+1:ℕ):ℝ)/denominator m

theorem rWeight_mass (m : ℕ) : (∑ i,rWeight m i)=1 := by
  unfold rWeight
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ=>2*((r+1:ℕ):ℝ)/denominator m) (m+1)]
  simp only [div_eq_mul_inv,←sum_mul,←mul_sum]
  have H := high_first_weight m
  have D : denominator m≠0 := (denom_pos m).ne'
  field_simp [D] at H ⊢
  nlinarith only [H]

def hiddenTree {n : ℕ} (X : Law n) (a b : ℝ) (m : ℕ) : Tree :=
  binary (1/2) (by norm_num) (by norm_num) (tailTree X b)
    (.sample (m+1) (rWeight m) (fun i=>by unfold rWeight denominator; positivity) (rWeight_mass m)
      (fun i=>.choice (.terminal b) (suffixTree X a i.val)))

def revealedTree {n : ℕ} (X : Law n) (a b : ℝ) (m : ℕ) : Tree :=
  binary (1/2) (by norm_num) (by norm_num) (tailTree X b)
    (.sample (m+1) (rWeight m) (fun i=>by unfold rWeight denominator; positivity) (rWeight_mass m)
      (fun i=>revealedSuffixTree X a b i.val))

theorem hiddenTree_value {n : ℕ} (X : Law n) (a b : ℝ) (m : ℕ) :
    value (hiddenTree X a b m)=hiddenFamily X a b m := by
  unfold hiddenTree hiddenFamily
  rw [binary_value,tailTree_value,value]
  simp only [rWeight,value,suffixTree_value]
  rw [Fin.sum_univ_eq_sum_range
    (fun r : ℕ=>2*((r+1:ℕ):ℝ)/denominator m*max b (suffix X a r)) (m+1),mul_sum]
  have E (r : ℕ) : (1-1/2)*(2*((r+1:ℕ):ℝ)/denominator m*max b (suffix X a r)) =
      ((r+1:ℕ):ℝ)*max b (suffix X a r)/denominator m := by ring
  have S :
      (∑ r∈range (m+1), (1-1/2)*(2*((r+1:ℕ):ℝ)/denominator m*max b (suffix X a r))) =
      (∑ r∈range (m+1), ((r+1:ℕ):ℝ)*max b (suffix X a r))/denominator m := by
    calc
      _ = ∑ r∈range (m+1), ((r+1:ℕ):ℝ)*max b (suffix X a r)/denominator m :=
        sum_congr rfl fun r _=>E r
      _ = _ := by simp only [div_eq_mul_inv,sum_mul]
  rw [S]
  ring

theorem revealedTree_value {n : ℕ} (X : Law n) (a b : ℝ) (m : ℕ) :
    value (revealedTree X a b m)=revealedFamily X a b m := by
  unfold revealedTree revealedFamily
  rw [binary_value,tailTree_value,value]
  simp only [rWeight,revealedSuffixTree_value]
  rw [Fin.sum_univ_eq_sum_range
    (fun r : ℕ=>2*((r+1:ℕ):ℝ)/denominator m*(revealTerm X a b r/((r+1:ℕ):ℝ))) (m+1),mul_sum]
  have E (r : ℕ) : (1-1/2)*(2*((r+1:ℕ):ℝ)/denominator m*
      (revealTerm X a b r/((r+1:ℕ):ℝ)))=revealTerm X a b r/denominator m := by
    have H : ((r+1:ℕ):ℝ)≠0 := by positivity
    have D : denominator m≠0 := (denom_pos m).ne'
    field_simp [H,D]
    <;> ring
  have S :
      (∑ r∈range (m+1), (1-1/2)*(2*((r+1:ℕ):ℝ)/denominator m*
        (revealTerm X a b r/((r+1:ℕ):ℝ)))) =
      (∑ r∈range (m+1), revealTerm X a b r)/denominator m := by
    calc
      _ = ∑ r∈range (m+1), revealTerm X a b r/denominator m :=
        sum_congr rfl fun r _=>E r
      _ = _ := by simp only [div_eq_mul_inv,sum_mul]
  rw [S]
  ring

theorem sharp_game_family (m : ℕ) :
    ∃ j≤m, (∀ i≤m,loss m i≤loss m j) ∧
      (∀ {n : ℕ} (X : Law n) (a b : ℝ), 0≤a → a≤b →
        (1-loss m j)*value (revealedTree X a b m)≤value (hiddenTree X a b m)) ∧
      (∀ ε : ℝ,0<ε → ∃ X : Law 2,∃ b : ℝ,
        1≤b ∧ 0<value (revealedTree X 1 b m) ∧
        value (hiddenTree X 1 b m)<(1-loss m j+ε)*value (revealedTree X 1 b m)) := by
  simpa only [revealedTree_value,hiddenTree_value] using sharp_repeated_sure_family m

#print axioms value_attained
#print axioms value_dominates
#print axioms hiddenTree_value
#print axioms revealedTree_value
#print axioms sharp_game_family
end
end OrderValue
