import MathProofs.OrderValueManySure.ManySureHiddenModel
namespace ManySure
open OrderValue
noncomputable section

def seeded {n : ℕ} (F : Fin n→ℝ→ℝ) (t : ℝ) : List (Fin n)→ℝ
  | []=>t
  | i::L=>F i (seeded F t L)

theorem seeded_append {n : ℕ} (F : Fin n→ℝ→ℝ) (L M : List (Fin n)) (t : ℝ) :
    seeded F t (L++M)=seeded F (seeded F t M) L := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [seeded,ih]

theorem revealed_eq_seeded {n : ℕ} (F : Fin n→ℝ→ℝ) (L : List (Fin n)) :
    revealedStage F L=seeded F 0 L := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [revealedStage,seeded,ih]

def specialOnly {n : ℕ} (a b : Fin n) (L : List (Fin n)) := L.filter (fun i=>i=a || i=b)

theorem seeded_ge {n : ℕ} (a b : Fin n) (A B : ℝ→ℝ) (hA : ∀ t,1≤A t) (hB : ∀ t,1≤B t)
    (t : ℝ) (ht : 1≤t) (L : List (Fin n)) : 1≤seeded (maps a b A B) t L := by
  induction L with
  | nil => exact ht
  | cons i L ih =>
    rw [seeded]
    by_cases ia : i=a
    · simp [maps,ia,hA]
    · by_cases ib : i=b
      · subst i; simp [maps,ia,hB]
      · simp [maps,ia,ib,sure]

theorem seeded_filter {n : ℕ} (a b : Fin n) (A B : ℝ→ℝ) (hA : ∀ t,1≤A t) (hB : ∀ t,1≤B t)
    (t : ℝ) (ht : 1≤t) (L : List (Fin n)) :
    seeded (maps a b A B) t L=seeded (maps a b A B) t (specialOnly a b L) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    by_cases ia : i=a
    · simp [specialOnly,ia,seeded,ih]
    · by_cases ib : i=b
      · simp [specialOnly,ia,ib,seeded,ih]
      · have hg := seeded_ge a b A B hA hB t ht (specialOnly a b L)
        simp [specialOnly,ia,ib,seeded,maps,sure,ih] at hg ⊢
        exact hg

theorem revealed_last {n : ℕ} (a b : Fin n) (A B : ℝ→ℝ) (hA : ∀ t,1≤A t) (hB : ∀ t,1≤B t)
    (hA0 : A 0=1) (hB0 : B 0=1) (i : Fin n) (L : List (Fin n)) :
    revealedStage (maps a b A B) (L++[i])=seeded (maps a b A B) 1 (specialOnly a b L) := by
  have E : maps a b A B i 0=1 := by
    by_cases ia : i=a
    · simp [maps,ia,hA0]
    · by_cases ib : i=b
      · subst i; simp [maps,ia,hB0]
      · simp [maps,ia,ib,sure]
  rw [revealed_eq_seeded,seeded_append]
  change seeded (maps a b A B) (maps a b A B i 0) L=_
  rw [E,seeded_filter a b A B hA hB 1 le_rfl]

theorem revealed_last_a {n : ℕ} (a b : Fin n) (A B : ℝ→ℝ) (hab : a≠b)
    (hA : ∀ t,1≤A t) (hB : ∀ t,1≤B t) (hA0 : A 0=1) (hB0 : B 0=1)
    (L : List (Fin n)) (H : specialOnly a b L=[b]) :
    revealedStage (maps a b A B) (L++[a])=B 1 := by
  rw [revealed_last a b A B hA hB hA0 hB0,H]
  simp [seeded,maps,Ne.symm hab]

theorem revealed_last_b {n : ℕ} (a b : Fin n) (A B : ℝ→ℝ)
    (hA : ∀ t,1≤A t) (hB : ∀ t,1≤B t) (hA0 : A 0=1) (hB0 : B 0=1)
    (L : List (Fin n)) (H : specialOnly a b L=[a]) :
    revealedStage (maps a b A B) (L++[b])=A 1 := by
  rw [revealed_last a b A B hA hB hA0 hB0,H]
  simp [seeded,maps]

theorem revealed_ab {n : ℕ} (a b : Fin n) (A B : ℝ→ℝ) (hab : a≠b)
    (hA : ∀ t,1≤A t) (hB : ∀ t,1≤B t) (hA0 : A 0=1) (hB0 : B 0=1)
    (L : List (Fin n)) (i : Fin n) (H : specialOnly a b L=[a,b]) :
    revealedStage (maps a b A B) (L++[i])=A (B 1) := by
  rw [revealed_last a b A B hA hB hA0 hB0,H]
  simp [seeded,maps,Ne.symm hab]

theorem revealed_ba {n : ℕ} (a b : Fin n) (A B : ℝ→ℝ) (hab : a≠b)
    (hA : ∀ t,1≤A t) (hB : ∀ t,1≤B t) (hA0 : A 0=1) (hB0 : B 0=1)
    (L : List (Fin n)) (i : Fin n) (H : specialOnly a b L=[b,a]) :
    revealedStage (maps a b A B) (L++[i])=B (A 1) := by
  rw [revealed_last a b A B hA hB hA0 hB0,H]
  simp [seeded,maps,Ne.symm hab]

#print axioms revealed_last
#print axioms revealed_last_a
#print axioms revealed_last_b
#print axioms revealed_ab
#print axioms revealed_ba
end
end ManySure
