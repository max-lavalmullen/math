import MathProofs.SequentialCompactMoments
import MathProofs.SequentialRobustLearning

/-! The original Bernoulli count model in finite moment coordinates. -/

set_option maxHeartbeats 1600000

open scoped BigOperators Topology
open Set
noncomputable section
namespace MathProofs.SequentialRobustLearning

open MathProofs.SequentialFiniteSaddle

abbrev CountIndex (T : ℕ) := Σ t : (Finset.Icc 1 T : Finset ℕ), Fin (t.val+1)

def countFirst (x : ℝ) (t k : ℕ) : ℝ :=
  (countLikelihood x t k true - countLikelihood x t k false) / 4

theorem countOracle_eq_ratio (x : ℝ) (t k : ℕ) :
    countOracle x t k = countFirst x t k / countProbability x t k := by
  unfold countOracle countFirst countProbability
  by_cases h : countLikelihood x t k true + countLikelihood x t k false = 0
  · simp [h]
  · field_simp [h]
    ring

theorem countLikelihood_nonneg {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (t k : ℕ) (state : Bool) :
    0 ≤ countLikelihood x t k state := by
  have ⟨h0,h1⟩ := hx
  rcases state with _ | _ <;> simp only [countLikelihood, Bool.false_eq_true, ↓reduceIte]
  all_goals
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
      (pow_nonneg (by linarith) _)
  
theorem countProbability_nonneg {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (t k : ℕ) :
    0 ≤ countProbability x t k := by
  unfold countProbability
  exact div_nonneg (add_nonneg (countLikelihood_nonneg hx t k true)
    (countLikelihood_nonneg hx t k false)) (by norm_num)

theorem countProbability_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (h1 : x < 1)
    (t k : ℕ) (hkt : k ≤ t) : 0 < countProbability x t k := by
  have hx0 := hx.1
  have hc : 0 < (t.choose k : ℝ) := by exact_mod_cast (Nat.choose_pos hkt)
  have hp : 0 < countLikelihood x t k true := by
    simp only [countLikelihood, ↓reduceIte]
    exact mul_pos (mul_pos hc (pow_pos (by linarith) _)) (pow_pos (by linarith) _)
  exact div_pos (add_pos_of_pos_of_nonneg hp (countLikelihood_nonneg hx t k false)) (by norm_num)

theorem countFirst_bounded {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (t k : ℕ) :
    |countFirst x t k| ≤ countProbability x t k / 2 := by
  have hA := countLikelihood_nonneg hx t k true
  have hB := countLikelihood_nonneg hx t k false
  unfold countFirst countProbability
  rw [abs_le]
  constructor <;> linarith

def countMoments (T : ℕ) (x : ℝ) : Moments (CountIndex T) :=
  (fun j ↦ countProbability x j.1.val j.2.val,
    fun j ↦ countFirst x j.1.val j.2.val,
    ∑ j : CountIndex T,
      (countFirst x j.1.val j.2.val)^2 / countProbability x j.1.val j.2.val)

theorem continuous_countLikelihood (t k : ℕ) (state : Bool) :
    Continuous (fun x ↦ countLikelihood x t k state) := by
  rcases state with _ | _ <;> simp only [countLikelihood, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem continuous_countProbability (t k : ℕ) :
    Continuous (fun x ↦ countProbability x t k) :=
  ((continuous_countLikelihood t k true).add (continuous_countLikelihood t k false)).div_const _

theorem continuous_countFirst (t k : ℕ) :
    Continuous (fun x ↦ countFirst x t k) :=
  ((continuous_countLikelihood t k true).sub (continuous_countLikelihood t k false)).div_const _

theorem continuousOn_countMoments (T : ℕ) :
    ContinuousOn (countMoments T) (Icc (0:ℝ) 1) := by
  let m (x : ℝ) (j : CountIndex T) := countProbability x j.1.val j.2.val
  let u (x : ℝ) (j : CountIndex T) := countFirst x j.1.val j.2.val
  have hm (j : CountIndex T) : Continuous (fun x ↦ m x j) :=
    continuous_countProbability j.1.val j.2.val
  have hu (j : CountIndex T) : Continuous (fun x ↦ u x j) :=
    continuous_countFirst j.1.val j.2.val
  have hmc : Continuous m := continuous_pi hm
  have huc : Continuous u := continuous_pi hu
  change ContinuousOn (fun x ↦ (m x, u x, ∑ j, (u x j)^2 / m x j)) _
  refine hmc.continuousOn.prodMk (huc.continuousOn.prodMk ?_)
  exact continuousOn_finset_sum _ (fun j _ ↦ continuousOn_weighted_sq
    (hm j).continuousOn (hu j).continuousOn (fun _ hx ↦ countFirst_bounded hx j.1.val j.2.val))

theorem value_countMoments (T : ℕ) (x : ℝ) : value (countMoments T x) = 0 := by
  simp [value_formula, countMoments, mass, first, second]

theorem risk_countMoments_eq_sum (T : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (d : CountIndex T → ℝ) :
    risk (countMoments T x) d = ∑ j : CountIndex T,
      countProbability x j.1.val j.2.val * (countOracle x j.1.val j.2.val - d j)^2 := by
  rw [risk_eq_value_add_of_bounded (countMoments T x) d (fun j ↦ countFirst_bounded hx j.1.val j.2.val),
    value_countMoments, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  change _ = _
  dsimp [mass, first, countMoments]
  rw [countOracle_eq_ratio]
  by_cases h : countProbability x j.1.val j.2.val = 0
  · simp [h]
  · field_simp [h]
    ring

#print axioms risk_countMoments_eq_sum


theorem risk_countMoments_normalized (T : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (d : ℕ → ℕ → ℝ) :
    risk (countMoments T x) (fun j ↦ d j.1.val j.2.val) / (T:ℝ) = finiteRisk T x d := by
  rw [risk_countMoments_eq_sum _ hx, finiteRisk, Fintype.sum_sigma]
  congr 1
  trans ∑ t ∈ (Finset.Icc 1 T).attach, ∑ k ∈ Finset.range (t.val+1),
    countProbability x t.val k * (countOracle x t.val k - d t.val k)^2
  · apply Finset.sum_congr rfl
    intro t _
    exact Fin.sum_univ_eq_sum_range
      (fun k ↦ countProbability x t.val k * (countOracle x t.val k - d t.val k)^2) _
  · exact Finset.sum_attach (Finset.Icc 1 T)
      (fun t : ℕ ↦ ∑ k ∈ Finset.range (t+1), countProbability x t k * (countOracle x t k - d t k)^2)

theorem firstDateLower_countMoments (T : ℕ) (hT : 1 ≤ T) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (d : CountIndex T → ℝ) :
    oneRisk x (d ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩, 0⟩)
      (d ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩, 1⟩) ≤ risk (countMoments T x) d := by
  rw [risk_countMoments_eq_sum _ hx, Fintype.sum_sigma]
  let t : (Finset.Icc 1 T : Finset ℕ) := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (Finset.Icc 1 T)))
    (f := fun j ↦ ∑ k : Fin (j.val+1),
      countProbability x j.val k.val * (countOracle x j.val k.val - d ⟨j,k⟩)^2)
    (fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (countProbability_nonneg hx j.val k.val) (sq_nonneg _))
    (Finset.mem_univ t)
  refine le_trans ?_ h
  apply le_of_eq
  let f (k : ℕ) : ℝ := d ⟨t, ⟨k % 2, Nat.mod_lt _ (by decide)⟩⟩
  calc
    _ = terminalCountRisk 1 x f := (terminalCountRisk_one x f).symm
    _ = _ := by
      change terminalCountRisk 1 x f = ∑ k : Fin 2,
        countProbability x 1 k.val * (countOracle x 1 k.val - d ⟨t,k⟩)^2
      rw [Fin.sum_univ_two]
      simp only [terminalCountRisk, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rfl

theorem positive_countMoments_midpoint (T : ℕ) (hT : 1 ≤ T) :
    0 < value ((1/2 : ℝ) • countMoments T 0 + (1/2 : ℝ) • countMoments T 1) := by
  let P := (1/2 : ℝ) • countMoments T 0 + (1/2 : ℝ) • countMoments T 1
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hmix := risk_mix (countMoments T 0) (countMoments T 1) (1/2) (report P)
  norm_num at hmix
  change value P = _ at hmix
  change 0 < value P
  rw [hmix]
  have ha := firstDateLower_countMoments T hT h0 (report P)
  have hb := firstDateLower_countMoments T hT h1 (report P)
  norm_num [oneRisk] at ha hb
  let t : (Finset.Icc 1 T : Finset ℕ) := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl,hT⟩⟩
  nlinarith [sq_nonneg (report P ⟨t, (0 : Fin 2)⟩ + 1/4),
    sq_nonneg (report P ⟨t, (1 : Fin 2)⟩ - 1/4)]

theorem bernoulli_moment_saddle (T : ℕ) (hT : 1 ≤ T) :
    let K := convexHull ℝ (countMoments T '' Icc 0 1)
    ∃ P ∈ K, (∀ i, 0 < mass P i) ∧ (∀ Q ∈ K, risk Q (report P) ≤ value P) ∧
      (∀ d, value P ≤ risk P d) ∧
      (∀ d, risk P d = value P → d = report P) := by
  intro K
  let s := countMoments T '' Icc 0 1
  have hc : IsCompact s := isCompact_Icc.image_of_continuousOn (continuousOn_countMoments T)
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, le_rfl⟩
  apply exists_unique_saddle_of_compact_source s hc (countMoments T 1) (value_countMoments T 1)
  · rintro _ ⟨x,hx,rfl⟩ i
    exact countFirst_bounded hx i.1.val i.2.val
  · rintro _ ⟨x,hx,rfl⟩ hne i
    have hlt : x < 1 := hx.2.lt_of_ne (fun h ↦ hne (congrArg (countMoments T) h))
    exact countProbability_pos hx hlt i.1.val i.2.val (by have := i.2.isLt; omega)
  · refine ⟨_, (convex_convexHull ℝ s) (subset_convexHull ℝ s ⟨0,h0,rfl⟩)
      (subset_convexHull ℝ s ⟨1,h1,rfl⟩) (a := 1/2) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num), positive_countMoments_midpoint T hT⟩

#print axioms bernoulli_moment_saddle

end MathProofs.SequentialRobustLearning
