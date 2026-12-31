import MathProofs.DecisionStoppingAdvicePrivate
namespace DecisionStoppingAdvice
open Finset DecisionStoppingPathwiseTransfer
noncomputable section
variable {n m : ℕ}

def tailMass (q : Fin (n+1) → ℝ) (l : Fin (n+1)) := ∑ k, if l<k then q k else 0

def pureBook (d : Fin (m+1) → Fin (n+1)) := univ.image d

theorem pureBook_nonempty (d : Fin (m+1) → Fin (n+1)) : (pureBook d).Nonempty :=
  ⟨d 0,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩

theorem pureBook_card_le (d : Fin (m+1) → Fin (n+1)) : (pureBook d).card ≤ m+1 := by
  simpa [pureBook] using card_image_le (s:=(univ : Finset (Fin (m+1)))) (f:=d)

def bookLast (d : Fin (m+1) → Fin (n+1)) := (pureBook d).max' (pureBook_nonempty d)

theorem pure_book_gain_bound (r c h : ℝ) (R : 1 ≤ r) (C : 0 ≤ c)
    (q : Fin (n+1) → ℝ) (QN : ∀ k,0 ≤ q k) (QS : ∑ k,q k=1)
    (QC : ∀ k,q k≤c) (QH : ∀ l,q l-(r-1)*tailMass q l≤h)
    (e : Fin (n+1) → Fin (m+1)) (d : Fin (m+1) → Fin (n+1)) :
    1-((m:ℝ)*c+h) ≤ ∑ k, q k * feeGame r 1 (d (e k)) k := by
  classical
  let S := pureBook d
  let l := bookLast d
  have hl : l∈S := S.max'_mem (pureBook_nonempty d)
  have hmax (k : Fin (n+1)) : d (e k) ≤ l := S.le_max' _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
  have T (k : Fin (n+1)) : 1-(if k∈S then (1:ℝ) else 0)+(r-1)*(if l<k then 1 else 0) ≤ feeGame r 1 (d (e k)) k := by
    by_cases H : l<k
    · have K : k∉S := fun hk => (not_le_of_gt H) (S.le_max' k hk)
      have DL : d (e k)<k := (hmax k).trans_lt H
      simp [H,K,feeGame,DL]
    · by_cases K : k∈S
      · simp [H,K];exact feeGame_nonneg r 1 (by linarith) (by norm_num) _ _
      · have E : d (e k) ≠ k := fun E => K (mem_image.mpr ⟨_,mem_univ _,E⟩)
        rcases lt_or_gt_of_ne E with L|L
        · simp [H,K,feeGame,L];exact R
        · simp [H,K,feeGame,not_lt.mpr L.le,L]
  have U : (∑ k∈S, q k) ≤ (m:ℝ)*c+q l := by
    have HS : (S.erase l).card ≤ m := by
      have V := pureBook_card_le d
      have E := card_erase_of_mem hl
      change S.card ≤ m+1 at V
      omega
    calc
      _ = ∑ k∈S.erase l, q k + q l := by rw [sum_erase_add _ _ hl]
      _ ≤ (∑ _k∈S.erase l, c)+q l := add_le_add_right (sum_le_sum fun k _=>QC k) _
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast HS) C) _
  have W : 1-(∑ k∈S,q k)+(r-1)*tailMass q l ≤ ∑ k, q k*feeGame r 1 (d (e k)) k := by
    calc
      _ = ∑ k, q k*(1-(if k∈S then 1 else 0)+(r-1)*(if l<k then 1 else 0)) := by
        simp_rw [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib]
        rw [QS]
        have X : (∑ k : Fin (n+1), q k * (if k ∈ S then 1 else 0))=∑ k∈S,q k := by
          simp only [mul_ite,mul_one,mul_zero,←sum_filter]
          simp
        have Y (k : Fin (n+1)) : q k * ((r-1)*(if l<k then 1 else 0)) = (r-1)*(if l<k then q k else 0) := by
          split <;> simp <;> ring
        simp_rw [X,Y,←mul_sum,tailMass]
      _ ≤ _ := sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (T k) (QN k)
  have Q := QH l
  linarith

/-- At a known adversarial distribution, private randomization on either
side cannot improve the optimal pure-code Bayes risk. -/
theorem bayes_derandomize (a b : ℝ) (q : Fin (n+1) → ℝ) (QN : ∀ k,0 ≤ q k)
    (E : Fin (n+1) → Fin (m+1) → ℝ) (D : Fin (m+1) → Fin (n+1) → ℝ)
    (EN : ∀ k z,0 ≤ E k z) (ES : ∀ k,∑ z,E k z=1)
    (DN : ∀ z j,0 ≤ D z j) (DS : ∀ z,∑ j,D z j=1) :
    ∃ (e : Fin (n+1) → Fin (m+1)) (d : Fin (m+1) → Fin (n+1)),
      ∑ k, q k*feeGame a b (d (e k)) k ≤ ∑ k,q k*privateRisk a b E D k := by
  classical
  obtain ⟨e,he⟩ := derandomize_encoder a b E D EN ES
  let cost (z : Fin (m+1)) (j : Fin (n+1)) := ∑ k, if e k=z then q k*feeGame a b j k else 0
  have Hd (z : Fin (m+1)) : ∃ j : Fin (n+1),∀ l,cost z j ≤ cost z l := by
    obtain ⟨j,_,hj⟩ := exists_min_image (univ : Finset (Fin (n+1))) (cost z) (by simp)
    exact ⟨j,fun l=>hj l (mem_univ l)⟩
  choose d hd using Hd
  have X : (∑ k, q k*feeGame a b (d (e k)) k)=∑ z,cost z (d z) := by
    simp only [cost]
    rw [sum_comm]
    apply sum_congr rfl; intro k _
    rw [sum_eq_single (e k)]
    · simp
    · intro z _ hz; simp [Ne.symm hz]
    · simp
  have Y : (∑ z,∑ j,D z j*cost z j)=∑ k,q k*dateRisk a b (D (e k)) k := by
    simp_rw [cost,mul_sum]
    rw [sum_comm]
    -- commute each inner date sum with type sum, then regroup
    calc
      _ = ∑ j : Fin (n+1), ∑ k : Fin (n+1), ∑ z : Fin (m+1),
        D z j * (if e k=z then q k*feeGame a b j k else 0) := by
        apply sum_congr rfl;intro j _;rw [sum_comm]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl;intro k _
        unfold dateRisk
        rw [mul_sum]
        apply sum_congr rfl;intro j _
        rw [sum_eq_single (e k)]
        · simp;ring
        · intro z _ hz; simp [Ne.symm hz]
        · simp
  refine ⟨e,d,?_⟩
  rw [X]
  calc
    _ = ∑ z, ∑ j, D z j*cost z (d z) := by
      apply sum_congr rfl;intro z _;rw [←sum_mul,DS,one_mul]
    _ ≤ ∑ z,∑ j,D z j*cost z j := sum_le_sum fun z _=>sum_le_sum fun j _=>
      mul_le_mul_of_nonneg_left (hd z j) (DN z j)
    _ = _ := Y
    _ ≤ _ := sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (he k) (QN k)

/-- Truncated reverse-geometric prior dual certificate is valid against
all finite shared-seed mixtures, not just deterministic codebooks. -/
theorem shared_asym_dual {U : Type*} [Fintype U] (r c h : ℝ) (R : 1 ≤ r) (C : 0 ≤ c)
    (q : Fin (n+1) → ℝ) (QN : ∀ k,0 ≤ q k) (QS : ∑ k,q k=1)
    (QC : ∀ k,q k≤c) (QH : ∀ l,q l-(r-1)*tailMass q l≤h)
    (π : U → ℝ) (PN : ∀ z,0 ≤ π z) (PS : ∑ z,π z=1)
    (E : U → Fin (n+1) → Fin (m+1) → ℝ) (D : U → Fin (m+1) → Fin (n+1) → ℝ)
    (EN : ∀ u k z,0 ≤ E u k z) (ES : ∀ u k,∑ z,E u k z=1)
    (DN : ∀ u z j,0 ≤ D u z j) (DS : ∀ u z,∑ j,D u z j=1) :
    ∃ k, 1-((m:ℝ)*c+h) ≤ ∑ u,π u*privateRisk r 1 (E u) (D u) k := by
  classical
  let g := 1-((m:ℝ)*c+h)
  have H (u : U) : g ≤ ∑ k,q k*privateRisk r 1 (E u) (D u) k := by
    obtain ⟨e,d,hd⟩ := bayes_derandomize r 1 q QN (E u) (D u) (EN u) (ES u) (DN u) (DS u)
    exact (pure_book_gain_bound r c h R C q QN QS QC QH e d).trans hd
  have T : g ≤ ∑ k,q k*(∑ u,π u*privateRisk r 1 (E u) (D u) k) := by
    calc
      g = ∑ u,π u*g := by rw [←sum_mul,PS,one_mul]
      _ ≤ ∑ u,π u*(∑ k,q k*privateRisk r 1 (E u) (D u) k) :=
        sum_le_sum fun u _=>mul_le_mul_of_nonneg_left (H u) (PN u)
      _ = _ := by
        simp_rw [mul_sum];rw [sum_comm]
        apply sum_congr rfl;intro k _;apply sum_congr rfl;intro u _;ring
  by_contra! X
  obtain ⟨k,hk⟩ : ∃ k,0 < q k := by
    by_contra! H;have Z : ∑ k,q k≤0 := by exact sum_nonpos fun k _=>H k
    linarith
  have L : (∑ k,q k*(∑ u,π u*privateRisk r 1 (E u) (D u) k)) < ∑ k,q k*g := by
    apply sum_lt_sum
    · intro j _;exact mul_le_mul_of_nonneg_left (X j).le (QN j)
    · exact ⟨k,mem_univ _,mul_lt_mul_of_pos_left (X k) hk⟩
  rw [←sum_mul,QS,one_mul] at L
  exact (not_lt_of_ge T) L

#print axioms pure_book_gain_bound
#print axioms bayes_derandomize
#print axioms shared_asym_dual
end
end DecisionStoppingAdvice
