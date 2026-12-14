import MathProofs.SequentialFiniteMinimax
import Mathlib.Data.Fintype.Powerset

/-! Ordered binary histories as the set of positive positions, with no
approximation at the noiseless endpoint. -/
open scoped BigOperators
open MeasureTheory Set Finset
namespace MathProofs.SequentialRobustLearning
noncomputable section

abbrev History (t : ℕ) := Finset (Fin t)
abbrev HistoryReport := (t : ℕ) → History t → ℝ

def positiveBitChance (x : ℝ) (state : Bool) : ℝ :=
  if state then (1+x)/2 else (1-x)/2

def rawLikelihood (x : ℝ) (t k : ℕ) (state : Bool) : ℝ :=
  (positiveBitChance x state)^k * (1-positiveBitChance x state)^(t-k)

def historyLikelihood (x : ℝ) (t : ℕ) (h : History t) (state : Bool) : ℝ :=
  ∏ j : Fin t, (if j ∈ h then positiveBitChance x state else 1-positiveBitChance x state)

def rawProbability (x : ℝ) (t k : ℕ) : ℝ :=
  (rawLikelihood x t k true + rawLikelihood x t k false)/2

def historyProbability (x : ℝ) (t : ℕ) (h : History t) : ℝ :=
  (historyLikelihood x t h true + historyLikelihood x t h false)/2

def historyOracle (x : ℝ) (t : ℕ) (h : History t) : ℝ :=
  (historyLikelihood x t h true - historyLikelihood x t h false) /
  (2 * (historyLikelihood x t h true + historyLikelihood x t h false))

def historyFiber (t k : ℕ) : Finset (History t) :=
  (univ : Finset (Fin t)).powersetCard k

theorem card_historyFiber (t k : ℕ) : (historyFiber t k).card = t.choose k := by
  simp [historyFiber, card_powersetCard]

theorem mem_historyFiber {t k : ℕ} {h : History t} :
    h ∈ historyFiber t k ↔ h.card = k := by
  simp [historyFiber, mem_powersetCard]

theorem countLikelihood_factor (x : ℝ) (t k : ℕ) (state : Bool) :
    countLikelihood x t k state = (t.choose k : ℝ) * rawLikelihood x t k state := by
  unfold countLikelihood rawLikelihood positiveBitChance
  ring

theorem countProbability_factor (x : ℝ) (t k : ℕ) :
    countProbability x t k = (t.choose k : ℝ) * rawProbability x t k := by
  simp only [countProbability, countLikelihood_factor, rawProbability]
  ring

theorem historyLikelihood_eq_raw (x : ℝ) (t : ℕ) (h : History t) (state : Bool) :
    historyLikelihood x t h state = rawLikelihood x t h.card state := by
  have hf : ((univ : Finset (Fin t)).filter (fun j ↦ j ∈ h)) = h := by ext; simp
  have hc : (univ.filter (fun j : Fin t ↦ j ∉ h)).card = t - h.card := by
    have he : univ.filter (fun j : Fin t ↦ j ∉ h) = (univ : Finset (Fin t)) \ h := by ext; simp
    rw [he,card_sdiff (subset_univ h),card_univ,Fintype.card_fin]
  simp only [historyLikelihood,rawLikelihood, prod_ite, prod_const,hf,hc]

theorem historyProbability_eq_raw (x : ℝ) (t : ℕ) (h : History t) :
    historyProbability x t h = rawProbability x t h.card := by
  simp [historyProbability,rawProbability,historyLikelihood_eq_raw]

theorem rawProbability_nonneg {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (t k : ℕ) :
    0 ≤ rawProbability x t k := by
  obtain ⟨h0,h1⟩ := hx
  unfold rawProbability rawLikelihood positiveBitChance
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h2 : 0 ≤ (1+x)/2 := by linarith
  have h3 : 0 ≤ 1-(1+x)/2 := by linarith
  have h4 : 0 ≤ (1-x)/2 := by linarith
  have h5 : 0 ≤ 1-(1-x)/2 := by linarith
  positivity

theorem historyOracle_eq_count (x : ℝ) (t : ℕ) (h : History t) :
    historyOracle x t h = countOracle x t h.card := by
  have hk : h.card ≤ t := by simpa using card_le_univ h
  have hc : (t.choose h.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  unfold historyOracle countOracle
  simp only [historyLikelihood_eq_raw,countLikelihood_factor]
  by_cases H : rawLikelihood x t h.card true + rawLikelihood x t h.card false = 0
  · rw [H,mul_zero,div_zero]
    have K : (t.choose h.card : ℝ) * rawLikelihood x t h.card true +
      (t.choose h.card : ℝ) * rawLikelihood x t h.card false = 0 := by rw [← mul_add,H,mul_zero]
    rw [K,mul_zero,div_zero]
  · field_simp [hc,H,← mul_add]
    <;> ring

theorem history_sum_by_counts (t : ℕ) (F : History t → ℝ) :
    (∑ h : History t, F h) = ∑ k ∈ range (t+1), ∑ h ∈ historyFiber t k, F h := by
  have H : ∀ h ∈ (univ : Finset (History t)), h.card ∈ range (t+1) := by
    intro h _
    simpa [Nat.lt_succ_iff] using card_le_univ h
  rw [← sum_fiberwise_of_maps_to H F]
  simp only [historyFiber,powersetCard_eq_filter,Finset.powerset_univ]

theorem historyLikelihood_push_count (x : ℝ) (t k : ℕ) (state : Bool) :
    (∑ h ∈ historyFiber t k, historyLikelihood x t h state) = countLikelihood x t k state := by
  rw [countLikelihood_factor, ← card_historyFiber, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro h hh
  rw [historyLikelihood_eq_raw, mem_historyFiber.mp hh]

theorem historyProbability_push_count (x : ℝ) (t k : ℕ) :
    (∑ h ∈ historyFiber t k, historyProbability x t h) = countProbability x t k := by
  rw [countProbability_factor, ← card_historyFiber, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro h hh
  rw [historyProbability_eq_raw, mem_historyFiber.mp hh]

/-- This normalization is of the actual product history law. -/
theorem historyLikelihood_sum_one (x : ℝ) (t : ℕ) (state : Bool) :
    (∑ h : History t, historyLikelihood x t h state) = 1 := by
  rw [history_sum_by_counts]
  simp_rw [historyLikelihood_push_count,countLikelihood_factor,rawLikelihood]
  let p := positiveBitChance x state
  calc
    (∑ k ∈ range (t+1), (t.choose k : ℝ) * (p ^ k * (1-p) ^ (t-k))) =
        (p + (1-p))^t := by
      rw [add_pow]
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by ring_nf

def orderAveraged (d : HistoryReport) (t k : ℕ) : ℝ :=
  (∑ h ∈ historyFiber t k, d t h) / ((historyFiber t k).card : ℝ)

def HistoryForecastAdmissible (d : HistoryReport) : Prop :=
  ∀ t h, d t h ∈ Icc (-(1:ℝ)/2) (1/2)

theorem orderAveraged_admissible {d : HistoryReport} (hd : HistoryForecastAdmissible d) :
    CountForecastAdmissible (orderAveraged d) := by
  intro t k
  by_cases hn : (historyFiber t k).card = 0
  · norm_num [orderAveraged,hn]
  have hp : (0 : ℝ) < (historyFiber t k).card := by exact_mod_cast Nat.pos_of_ne_zero hn
  constructor
  · unfold orderAveraged
    apply (le_div_iff₀ hp).2
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun h _ ↦ (hd t h).1)
  · unfold orderAveraged
    apply (div_le_iff₀ hp).2
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun h _ ↦ (hd t h).2)

theorem finset_square_average {α : Type*} (s : Finset α) (sp : s.Nonempty)
    (d : α → ℝ) (a : ℝ) :
    let m := (∑ h ∈ s,d h)/(s.card : ℝ)
    (∑ h ∈ s,(a-d h)^2) = s.card*(a-m)^2 + ∑ h ∈ s,(d h-m)^2 := by
  let m := (∑ h ∈ s,d h)/(s.card : ℝ)
  have hp : (s.card : ℝ) ≠ 0 := by exact_mod_cast sp.card_ne_zero
  have H : (∑ h ∈ s,(d h-m)) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    dsimp [m]
    field_simp
    <;> ring
  have HE (h : α) : (a-d h)^2 = (a-m)^2 + (d h-m)^2 - (2*(a-m))*(d h-m) := by ring
  simp_rw [HE,sum_sub_distrib,sum_add_distrib,← mul_sum,H,mul_zero,sub_zero,sum_const,nsmul_eq_mul]
  rfl

def orderedRisk (T : ℕ) (x : ℝ) (d : HistoryReport) : ℝ :=
  (∑ t ∈ Icc 1 T, ∑ h : History t,
    historyProbability x t h * (historyOracle x t h - d t h)^2) / (T : ℝ)

theorem orderedRisk_count_exact (T : ℕ) (x : ℝ) (d : ℕ → ℕ → ℝ) :
    orderedRisk T x (fun t h ↦ d t h.card) = finiteRisk T x d := by
  unfold orderedRisk finiteRisk
  congr 1
  apply sum_congr rfl
  intro t _
  rw [history_sum_by_counts]
  apply sum_congr rfl
  intro k _
  calc
    _ = ∑ h ∈ historyFiber t k, historyProbability x t h * (countOracle x t k-d t k)^2 := by
      apply sum_congr rfl
      intro h hh
      change historyProbability x t h * (historyOracle x t h-d t h.card)^2 = _
      rw [historyOracle_eq_count, mem_historyFiber.mp hh]
    _ = _ := by rw [← sum_mul, historyProbability_push_count]

theorem orderedRisk_ge_count (T : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (d : HistoryReport) :
    finiteRisk T x (orderAveraged d) ≤ orderedRisk T x d := by
  unfold finiteRisk orderedRisk
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro t _
  rw [history_sum_by_counts]
  apply sum_le_sum
  intro k hk
  have hp : (historyFiber t k).Nonempty := by
    apply card_pos.mp
    rw [card_historyFiber]
    exact Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hk))
  simp only [orderAveraged]
  have HF (h : History t) (hh : h ∈ historyFiber t k) :
      historyProbability x t h * (historyOracle x t h - d t h)^2 =
      rawProbability x t k * (countOracle x t k - d t h)^2 := by
    rw [historyProbability_eq_raw,historyOracle_eq_count,mem_historyFiber.mp hh]
  rw [sum_congr rfl HF, ← mul_sum, finset_square_average _ hp,
    countProbability_factor, ← card_historyFiber]
  have hN := rawProbability_nonneg hx t k
  have hS : 0 ≤ ∑ h ∈ historyFiber t k,
      (d t h - (∑ a ∈ historyFiber t k,d t a)/((historyFiber t k).card : ℝ))^2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [mul_comm ((historyFiber t k).card : ℝ) (rawProbability x t k),mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hS) hN

#print axioms historyLikelihood_sum_one
#print axioms historyOracle_eq_count
#print axioms orderAveraged_admissible
#print axioms orderedRisk_ge_count
end
end MathProofs.SequentialRobustLearning
