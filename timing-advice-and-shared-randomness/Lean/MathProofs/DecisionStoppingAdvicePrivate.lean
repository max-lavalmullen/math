import MathProofs.DecisionStoppingGeometricDateGame
import Mathlib.Data.Finset.Sort
namespace DecisionStoppingAdvice
open Finset DecisionStoppingPathwiseTransfer
noncomputable section
variable {n m s : ℕ}

def dateRisk (a b : ℝ) (α : Fin (n+1) → ℝ) (k : Fin (n+1)) : ℝ :=
  ∑ j, α j * feeGame a b j k

def privateRisk (a b : ℝ) (E : Fin (n+1) → Fin (m+1) → ℝ)
    (D : Fin (m+1) → Fin (n+1) → ℝ) (k : Fin (n+1)) : ℝ :=
  ∑ z, E k z * dateRisk a b (D z) k

def privateBound (a b : ℝ) (s : ℕ) := b*(1-1/geoSum (a/b) s)

theorem feeGame_nonneg (a b : ℝ) (A : 0 ≤ a) (B : 0 ≤ b)
    (j k : Fin (n+1)) : 0 ≤ feeGame a b j k := by
  unfold feeGame
  split <;> rename_i h
  · exact A
  · split <;> positivity

/-- Every randomized encoder is pointwise weakly dominated by a deterministic one. -/
theorem derandomize_encoder (a b : ℝ)
    (E : Fin (n+1) → Fin (m+1) → ℝ) (D : Fin (m+1) → Fin (n+1) → ℝ)
    (EN : ∀ k z, 0 ≤ E k z) (ES : ∀ k, ∑ z, E k z = 1) :
    ∃ e : Fin (n+1) → Fin (m+1), ∀ k, dateRisk a b (D (e k)) k ≤ privateRisk a b E D k := by
  classical
  have H (k : Fin (n+1)) : ∃ z : Fin (m+1), ∀ w, dateRisk a b (D z) k ≤ dateRisk a b (D w) k := by
    obtain ⟨z,_,hz⟩ := Finset.exists_min_image (univ : Finset (Fin (m+1))) (fun w => dateRisk a b (D w) k) (by simp)
    exact ⟨z,fun w => hz w (mem_univ w)⟩
  choose e he using H
  refine ⟨e,fun k => ?_⟩
  unfold privateRisk
  calc
    dateRisk a b (D (e k)) k = ∑ z, E k z * dateRisk a b (D (e k)) k := by rw [←sum_mul,ES k,one_mul]
    _ ≤ _ := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (he k z) (EN k z)

/-- A cell with at least s+1 dates exists whenever the capacity of m+1
cells of size at most s is too small. -/
theorem large_fiber (e : Fin (n+1) → Fin (m+1))
    (H : (m+1)*s < n+1) :
    ∃ z, s+1 ≤ (univ.filter (fun k => e k = z)).card := by
  classical
  by_contra! X
  have T : (n+1) = ∑ z : Fin (m+1), (univ.filter (fun k => e k = z)).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f:=e) (s:=univ) (t:=univ)
      (fun _ _ => mem_univ _))
  have U : (∑ z : Fin (m+1), (univ.filter (fun k => e k = z)).card) ≤
      ∑ _z : Fin (m+1), s := sum_le_sum fun z _ => by have := X z; omega
  simp at U
  omega

/-- Project a date to the least allowed date not earlier than it; if no
such date exists project to the last one. Ordered loss never increases. -/
theorem projected_row (a b : ℝ) (A : 0 ≤ a) (B : 0 ≤ b)
    (f : Fin (s+1) ↪o Fin (n+1)) (j : Fin (n+1)) :
    ∃ i : Fin (s+1), ∀ k : Fin (s+1), feeGame a b i k ≤ feeGame a b j (f k) := by
  classical
  by_cases H : ∃ i : Fin (s+1), j ≤ f i
  · let T := univ.filter (fun i : Fin (s+1) => j ≤ f i)
    have hn : T.Nonempty := by obtain ⟨i,hi⟩ := H; exact ⟨i,by simp [T,hi]⟩
    let i := T.min' hn
    have ji : j ≤ f i := (mem_filter.mp (T.min'_mem hn)).2
    refine ⟨i,fun k => ?_⟩
    rcases lt_trichotomy i k with h|h|h
    · have hh : j < f k := lt_of_le_of_lt ji (f.strictMono h)
      simp [feeGame,h,hh]
    · subst k
      simpa [feeGame] using feeGame_nonneg a b A B j (f i)
    · have hj : f k < j := by
        by_contra! hh
        have hk : k ∈ T := by simp [T,hh]
        exact (not_le_of_gt h) (T.min'_le k hk)
      simp [feeGame,not_lt.mpr h.le,h,not_lt.mpr hj.le,hj]
  · push_neg at H
    refine ⟨Fin.last s,fun k => ?_⟩
    have hj := H k
    have hk := Fin.le_last k
    by_cases he : k = Fin.last s
    · subst k
      simpa [feeGame] using feeGame_nonneg a b A B j (f (Fin.last s))
    · have hs : k < Fin.last s := lt_of_le_of_ne hk he
      simp [feeGame,not_lt.mpr hk,hs,not_lt.mpr hj.le,hj]

theorem subset_prior_lower (a b : ℝ) (A : 0 ≤ a) (B : 0 < b)
    (f : Fin (s+1) ↪o Fin (n+1)) (j : Fin (n+1)) :
    privateBound a b s ≤ ∑ k : Fin (s+1), geoDate (a/b) k.rev * feeGame a b j (f k) := by
  obtain ⟨i,hi⟩ := projected_row a b A B.le f j
  have h := geometric_date_saddle a b A B s
  dsimp at h
  rw [privateBound,←h.2.2.2.2.2 i]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hi k) (h.2.2.1 k)

theorem private_lower_deterministic (a b : ℝ) (A : 0 ≤ a) (B : 0 < b)
    (e : Fin (n+1) → Fin (m+1)) (D : Fin (m+1) → Fin (n+1) → ℝ)
    (DN : ∀ z j, 0 ≤ D z j) (DS : ∀ z, ∑ j, D z j = 1)
    (H : (m+1)*s < n+1) :
    ∃ k, privateBound a b s ≤ dateRisk a b (D (e k)) k := by
  classical
  obtain ⟨z,hz⟩ := large_fiber e H
  obtain ⟨S,HS,hS⟩ := exists_subset_card_eq hz
  let f : Fin (s+1) ↪o Fin (n+1) := S.orderEmbOfFin hS
  have hf (k : Fin (s+1)) : e (f k)=z :=
    (mem_filter.mp (HS (S.orderEmbOfFin_mem hS k))).2
  have h := geometric_date_saddle a b A B s
  dsimp at h
  have W : privateBound a b s ≤ ∑ k : Fin (s+1), geoDate (a/b) k.rev * dateRisk a b (D z) (f k) := by
    calc
      privateBound a b s = ∑ j, D z j * privateBound a b s := by rw [←sum_mul,DS,one_mul]
      _ ≤ ∑ j, D z j * (∑ k : Fin (s+1), geoDate (a/b) k.rev * feeGame a b j (f k)) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (subset_prior_lower a b A B f j) (DN z j)
      _ = _ := by
        simp_rw [dateRisk,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        apply sum_congr rfl
        intro j _
        ring
  by_contra! C
  have U : (∑ k : Fin (s+1), geoDate (a/b) k.rev * dateRisk a b (D z) (f k)) <
      ∑ k : Fin (s+1), geoDate (a/b) k.rev * privateBound a b s := by
    apply sum_lt_sum
    · intro k _; exact mul_le_mul_of_nonneg_left (by simpa [hf k] using (C (f k)).le) (h.2.2.1 k)
    · have hzpos : 0 < geoDate (a/b) (Fin.last s).rev := by
        simp [geoDate,Fin.rev_last,geoSum_pos (a/b) (div_nonneg A B.le)]
      refine ⟨Fin.last s,mem_univ _,mul_lt_mul_of_pos_left ?_ hzpos⟩
      simpa [hf (Fin.last s)] using C (f (Fin.last s))
  rw [←sum_mul,h.2.2.2.1,one_mul] at U
  exact (not_lt_of_ge W) U

theorem private_lower (a b : ℝ) (A : 0 ≤ a) (B : 0 < b)
    (E : Fin (n+1) → Fin (m+1) → ℝ) (D : Fin (m+1) → Fin (n+1) → ℝ)
    (EN : ∀ k z, 0 ≤ E k z) (ES : ∀ k, ∑ z, E k z = 1)
    (DN : ∀ z j, 0 ≤ D z j) (DS : ∀ z, ∑ j, D z j = 1)
    (H : (m+1)*s < n+1) :
    ∃ k, privateBound a b s ≤ privateRisk a b E D k := by
  obtain ⟨e,he⟩ := derandomize_encoder a b E D EN ES
  obtain ⟨k,hk⟩ := private_lower_deterministic a b A B e D DN DS H
  exact ⟨k,hk.trans (he k)⟩

end
end DecisionStoppingAdvice
