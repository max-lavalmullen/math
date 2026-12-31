import MathProofs.DecisionStoppingAdvicePrivate
namespace DecisionStoppingAdvice
open Finset DecisionStoppingPathwiseTransfer
noncomputable section
variable {n m s : ℕ}

def blockMessage (H : n+1 ≤ (m+1)*(s+1)) (k : Fin (n+1)) : Fin (m+1) :=
  ⟨k.val/(s+1), (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)⟩

def blockRank (k : Fin (n+1)) : Fin (s+1) :=
  ⟨k.val%(s+1),Nat.mod_lt _ (by omega)⟩

def blockDate (z : Fin (m+1)) (i : Fin (s+1)) : Fin (n+1) :=
  ⟨min n (z.val*(s+1)+i.val),by omega⟩

theorem blockDate_loss (a b : ℝ) (A : 0 ≤ a) (B : 0 ≤ b)
    (H : n+1 ≤ (m+1)*(s+1)) (k : Fin (n+1)) (i : Fin (s+1)) :
    feeGame a b (blockDate (blockMessage H k) i) k ≤ feeGame a b i (blockRank (s:=s) k) := by
  have Q : k.val/(s+1)*(s+1) + k.val%(s+1) = k.val := by
    have := Nat.div_add_mod k.val (s+1)
    rwa [Nat.mul_comm] 
  rcases lt_trichotomy i (blockRank (s:=s) k) with h|h|h
  · have hl : (blockDate (n:=n) (blockMessage H k) i).val < k.val := by
      change min n (k.val/(s+1)*(s+1)+i.val) < k.val
      have hh : i.val < k.val%(s+1) := h
      omega
    have hl' : blockDate (blockMessage H k) i < k := hl
    simp [feeGame,h,hl']
  · have he : i.val = k.val%(s+1) := congrArg Fin.val h
    have hl : blockDate (blockMessage H k) i = k := by
      apply Fin.ext
      change min n (k.val/(s+1)*(s+1)+i.val) = k.val
      omega
    rw [hl,h]
    simp [feeGame]
  · have hh : k.val%(s+1) < i.val := h
    have hl : k ≤ blockDate (blockMessage H k) i := by
      change k.val ≤ min n (k.val/(s+1)*(s+1)+i.val)
      omega
    rcases lt_or_eq_of_le hl with l|l
    · simp [feeGame,not_lt.mpr l.le,l,not_lt.mpr h.le,h]
    · rw [←l]
      simp [feeGame,not_lt.mpr h.le,h,B]

def blockDecoder (a b : ℝ) (z : Fin (m+1)) (j : Fin (n+1)) : ℝ :=
  ∑ i : Fin (s+1), if blockDate z i = j then geoDate (a/b) i else 0

theorem blockDecoder_nonneg (a b : ℝ) (A : 0 ≤ a) (B : 0 < b)
    (z : Fin (m+1)) (j : Fin (n+1)) :
    0 ≤ blockDecoder (s:=s) a b z j := by
  classical
  unfold blockDecoder
  exact sum_nonneg fun i _ => by
    split
    · exact (geoDate_sum (a/b) (div_nonneg A B.le) s).1 i
    · rfl

theorem blockDecoder_sum (a b : ℝ) (A : 0 ≤ a) (B : 0 < b)
    (z : Fin (m+1)) : ∑ j : Fin (n+1), blockDecoder (s:=s) a b z j = 1 := by
  classical
  unfold blockDecoder
  rw [sum_comm]
  simp [(geoDate_sum (a/b) (div_nonneg A B.le) s).2]

theorem blockDecoder_risk (a b : ℝ) (A : 0 ≤ a) (B : 0 < b)
    (H : n+1 ≤ (m+1)*(s+1)) (k : Fin (n+1)) :
    dateRisk a b (blockDecoder (s:=s) a b (blockMessage H k)) k ≤ privateBound a b s := by
  classical
  unfold dateRisk blockDecoder
  simp_rw [sum_mul]
  rw [sum_comm]
  have Q (i : Fin (s+1)) :
    (∑ j : Fin (n+1), (if blockDate (blockMessage H k) i = j then geoDate (a/b) i else 0) * feeGame a b j k) =
    geoDate (a/b) i * feeGame a b (blockDate (blockMessage H k) i) k := by
    rw [sum_eq_single (blockDate (blockMessage H k) i)]
    · simp
    · intro j _ h
      simp [Ne.symm h]
    · simp
  simp_rw [Q]
  have S := geometric_date_saddle a b A B s
  dsimp at S
  calc
    _ ≤ ∑ i : Fin (s+1), geoDate (a/b) i * feeGame a b i (blockRank (s:=s) k) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (blockDate_loss a b A B.le H k i) (S.1 i)
    _ = _ := S.2.2.2.2.1 _

theorem private_upper (a b : ℝ) (A : 0 ≤ a) (B : 0 < b)
    (H : n+1 ≤ (m+1)*(s+1)) :
    ∃ (E : Fin (n+1) → Fin (m+1) → ℝ) (D : Fin (m+1) → Fin (n+1) → ℝ),
      (∀ k z, 0 ≤ E k z) ∧ (∀ k, ∑ z, E k z = 1) ∧
      (∀ z j, 0 ≤ D z j) ∧ (∀ z, ∑ j, D z j = 1) ∧
      (∀ k, privateRisk a b E D k ≤ privateBound a b s) := by
  classical
  let E : Fin (n+1) → Fin (m+1) → ℝ := fun k z => if z = blockMessage H k then 1 else 0
  refine ⟨E,blockDecoder (s:=s) a b,?_,?_,blockDecoder_nonneg a b A B,
    blockDecoder_sum a b A B,?_⟩
  · intro k z; dsimp [E]; split <;> norm_num
  · intro k; simp [E]
  · intro k; unfold privateRisk; simp [E,blockDecoder_risk a b A B H k]

theorem private_exact (a b : ℝ) (A : 0 ≤ a) (B : 0 < b)
    (HL : (m+1)*s < n+1) (HU : n+1 ≤ (m+1)*(s+1)) :
    (∃ (E : Fin (n+1) → Fin (m+1) → ℝ) (D : Fin (m+1) → Fin (n+1) → ℝ),
      (∀ k z, 0 ≤ E k z) ∧ (∀ k, ∑ z, E k z = 1) ∧
      (∀ z j, 0 ≤ D z j) ∧ (∀ z, ∑ j, D z j = 1) ∧
      ∀ k, privateRisk a b E D k ≤ privateBound a b s) ∧
    (∀ (E : Fin (n+1) → Fin (m+1) → ℝ) (D : Fin (m+1) → Fin (n+1) → ℝ),
      (∀ k z, 0 ≤ E k z) → (∀ k, ∑ z, E k z = 1) →
      (∀ z j, 0 ≤ D z j) → (∀ z, ∑ j, D z j = 1) →
      ∃ k, privateBound a b s ≤ privateRisk a b E D k) := by
  exact ⟨private_upper a b A B HU,fun E D EN ES DN DS => private_lower a b A B E D EN ES DN DS HL⟩

#print axioms private_exact
end
end DecisionStoppingAdvice
