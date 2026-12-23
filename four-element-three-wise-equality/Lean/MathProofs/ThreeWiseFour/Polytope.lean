import MathProofs.ThreeWiseFour.Cone
import MathProofs.ThreeWiseFour.OrbitMap

namespace MathProofs.ThreeWiseFour.Cone
open scoped BigOperators
open MathProofs.ThreeWiseFour.Bits
open CorrelationGapFinite (expect marginal bit empty Admissible HasMarginals dirac single union inter included
  expect_add expect_dirac)
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem expect_sub (p q : Law) (f : Bundle → ℝ) :
    expect (fun S => p S - q S) f = expect p f - expect q f := by
  simp [expect, sub_mul, Finset.sum_sub_distrib]

def added (S : Bundle) (i : E) : Bundle := union S (single i)

theorem included_added (S : Bundle) (i : E) : included S (added S i) := by
  intro j hj
  simp [added,union,hj]

theorem union_added (S : Bundle) (i j : E) :
    union (added S i) (added S j) = added (added S i) j := by
  funext k
  cases hk : S k <;> simp [added,union,hk]

theorem inter_added (S : Bundle) {i j : E} (hij : i ≠ j) :
    inter (added S i) (added S j) = S := by
  funext k
  by_cases hi : k = i
  · subst k
    cases hi' : S i <;> simp [inter, added, union, single, hi', hij]
  · cases hk : S k <;> simp [inter, added, union, single, hk, hi]

inductive RowTag where
  | mono (S : Bundle) (i : E)
  | dr (S : Bundle) (i j : E) (hij : i ≠ j)

def coneRow : RowTag → Law
  | .mono S i => fun T => dirac (added S i) T - dirac S T
  | .dr S i j _ => fun T =>
      dirac (added S i) T + dirac (added S j) T - dirac S T - dirac (added (added S i) j) T

/-- Each elementary row is a valid inequality
on the original admissible set functions. -/
theorem coneRow_nonneg (row : RowTag) {f : Bundle → ℝ} (hf : Admissible f) :
    0 ≤ expect (coneRow row) f := by
  cases row with
  | mono S i =>
    simp only [coneRow, expect_sub, expect_dirac]
    exact sub_nonneg.mpr (hf.2.1 _ _ (included_added S i))
  | dr S i j hij =>
    simp only [coneRow, expect_sub, expect_add, expect_dirac]
    have hh := hf.2.2 (added S i) (added S j)
    rw [union_added, inter_added S hij] at hh
    linarith only [hh]

abbrev QLaw := Bundle → ℚ

def ofRat (p : QLaw) : Law := fun S => (p S : ℝ)

def diracQ (T : Bundle) : QLaw := fun S => if S = T then 1 else 0

def coneRowQ : RowTag → QLaw
  | .mono S i => fun T => diracQ (added S i) T - diracQ S T
  | .dr S i j _ => fun T =>
    diracQ (added S i) T + diracQ (added S j) T - diracQ S T - diracQ (added (added S i) j) T

theorem cast_diracQ (S : Bundle) (T : Bundle) : (diracQ S T : ℝ) = dirac S T := by
  unfold diracQ dirac
  split <;> simp_all

theorem cast_coneRowQ (r : RowTag) (T : Bundle) : (coneRowQ r T : ℝ) = coneRow r T := by
  cases r <;> simp [coneRowQ,coneRow,cast_diracQ]

def encodedRayValue (g : Fin 16 → ℤ) : Bundle → ℝ := fun S => (g (encBundle S) : ℝ)

def extendRay (v : Fin 15 → ℤ) : Fin 16 → ℤ := Fin.cases 0 v

def restrictNormalized (f : Bundle → ℝ) : Fin 15 → ℝ :=
  fun i=>f (decodedBundle i.succ)

theorem decoded_zero_empty : decodedBundle 0 = empty := by decide +kernel
theorem encode_empty_zero : encBundle empty = 0 := by rw [← decoded_zero_empty,coded_uncoded]

theorem reducedRowMatch_sound {m : ℕ} (rows : Fin m → Fin 15 → ℤ) (tags : Fin m → RowTag)
    (hr : ∀ j i, coneRowQ (tags j) (decodedBundle i.succ)=(rows j i : ℚ))
    (f : Bundle → ℝ) (hf : Admissible f) (h0 : f empty=0) :
    ∀ j,0≤rowLin (rows j) (restrictNormalized f) := by
  intro j
  have hx := coneRow_nonneg (tags j) hf
  have hEq : expect (coneRow (tags j)) f = rowLin (rows j) (restrictNormalized f) := by
    unfold expect
    rw [← (Equiv.sum_comp codec.symm (fun S => coneRow (tags j) S * f S))]
    change (∑ S : Fin 16, coneRow (tags j) (decodedBundle S)*f (decodedBundle S)) = _
    rw [Fin.sum_univ_succ,decoded_zero_empty,h0,mul_zero,zero_add]
    change (∑ i : Fin 15, coneRow (tags j) (decodedBundle i.succ)*f (decodedBundle i.succ)) =
      ∑ i : Fin 15, (rows j i : ℝ)*f (decodedBundle i.succ)
    apply Finset.sum_congr rfl
    intro i _
    have hh : (coneRowQ (tags j) (decodedBundle i.succ) : ℝ) = ((rows j i : ℚ) : ℝ) :=
      congrArg (fun r : ℚ => (r : ℝ)) (hr j i)
    rw [cast_coneRowQ] at hh
    push_cast at hh
    exact congrArg (fun a : ℝ => a*f (decodedBundle i.succ)) hh
  rwa [hEq] at hx

theorem rayRepresentation_extended {n : ℕ} (rays : Fin n → Fin 15 → ℤ)
    (f : Bundle → ℝ) (h0 : f empty=0)
    (h : InConicSpan (fun j=>rv (rays j)) (restrictNormalized f)) :
    ∃ a : Fin n → ℝ, (∀ j,0≤a j) ∧
      f = (fun S => ∑ j, a j*encodedRayValue (extendRay (rays j)) S) := by
  obtain ⟨a,ha,he⟩ := h
  refine ⟨a,ha,?_⟩
  funext S
  have hM (m : Fin 16) : f (decodedBundle m) =
      ∑ j, a j * encodedRayValue (extendRay (rays j)) (decodedBundle m) := by
    refine Fin.cases ?_ (fun i=>?_) m
    · simp [encodedRayValue,coded_uncoded,extendRay,decoded_zero_empty,encode_empty_zero,h0]
    · have hh := congrFun he i
      simpa [restrictNormalized,encodedRayValue,coded_uncoded,extendRay,rv,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hh
  simpa only [uncoded_coded] using hM (encBundle S)

def exactTags28 : Fin 28 → RowTag := ![.mono (decodedBundle 14) 0, .mono (decodedBundle 13) 1, .mono (decodedBundle 11) 2, .mono (decodedBundle 7) 3, .dr (decodedBundle 0) 0 1 (by decide), .dr (decodedBundle 4) 0 1 (by decide), .dr (decodedBundle 8) 0 1 (by decide), .dr (decodedBundle 12) 0 1 (by decide), .dr (decodedBundle 0) 0 2 (by decide), .dr (decodedBundle 2) 0 2 (by decide), .dr (decodedBundle 8) 0 2 (by decide), .dr (decodedBundle 10) 0 2 (by decide), .dr (decodedBundle 0) 0 3 (by decide), .dr (decodedBundle 2) 0 3 (by decide), .dr (decodedBundle 4) 0 3 (by decide), .dr (decodedBundle 6) 0 3 (by decide), .dr (decodedBundle 0) 1 2 (by decide), .dr (decodedBundle 1) 1 2 (by decide), .dr (decodedBundle 8) 1 2 (by decide), .dr (decodedBundle 9) 1 2 (by decide), .dr (decodedBundle 0) 1 3 (by decide), .dr (decodedBundle 1) 1 3 (by decide), .dr (decodedBundle 4) 1 3 (by decide), .dr (decodedBundle 5) 1 3 (by decide), .dr (decodedBundle 0) 2 3 (by decide), .dr (decodedBundle 1) 2 3 (by decide), .dr (decodedBundle 2) 2 3 (by decide), .dr (decodedBundle 3) 2 3 (by decide)]
theorem exact_rows_tags :
    ∀ j i, coneRowQ (exactTags28 j) (decodedBundle i.succ)=(coneRows j i : ℚ) := by
  decide +kernel

theorem normalizedRows (f : Bundle → ℝ) (hf : Admissible f) (h0 : f empty=0) :
    ∀ j, 0≤rowLin (coneRows j) (restrictNormalized f) :=
  reducedRowMatch_sound coneRows exactTags28 exact_rows_tags f hf h0


theorem ray_binding : ∀ j s, ExactRayOrbits.rays j s = Fin.cases 0 (dd13.w j) s := by
  decide +kernel

theorem normalized_generated (f : Bundle → ℝ) (hf : Admissible f) (h0 : f empty=0) :
    ∃ w : Fin 41 → ℝ, (∀ j,0≤w j) ∧ f=fun S => ∑ j,w j*encodedRayValue (ExactRayOrbits.rays j) S := by
  obtain ⟨w,hw,he⟩ := rayRepresentation_extended dd13.w f h0
    ((four_cone_generated _).mp (normalizedRows f hf h0))
  refine ⟨w,hw,?_⟩
  rw [he]
  funext S
  apply Finset.sum_congr rfl
  intro j _
  have hj : extendRay (dd13.w j) = ExactRayOrbits.rays j := funext fun i => (ray_binding j i).symm
  rw [hj]

#print axioms normalized_generated
#print axioms exact_rows_tags
#print axioms ray_binding
end
end MathProofs.ThreeWiseFour.Cone
