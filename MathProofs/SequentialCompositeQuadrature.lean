import MathProofs.SequentialAnalyticQuadrature

/-! Composite use of the same exact rational rule with analytic error summed
over all panels. -/
open scoped Topology BigOperators NNReal ENNReal
open Set Filter MeasureTheory Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section

def panelStep (a b : ℝ) (n : ℕ) := (b-a)/(n:ℝ)
def panelPoint (a b : ℝ) (n j : ℕ) := a+panelStep a b n*(j:ℝ)
def panelCenter (a b : ℝ) (n j : ℕ) := panelPoint a b n j + panelStep a b n/2

def compositePanelRule (a b : ℝ) (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, affinePanelRule (panelCenter a b n j) (panelStep a b n/2) g

theorem panelPoint_center (a b : ℝ) (n j : ℕ) :
    panelPoint a b n j = panelCenter a b n j-panelStep a b n/2 := by
  unfold panelCenter; ring

theorem panelPoint_succ_center (a b : ℝ) (n j : ℕ) :
    panelPoint a b n (j+1) = panelCenter a b n j+panelStep a b n/2 := by
  unfold panelCenter panelPoint
  push_cast
  ring

theorem panelPoint_first (a b : ℝ) (n : ℕ) : panelPoint a b n 0 = a := by simp [panelPoint]

theorem panelPoint_last (a b : ℝ) {n : ℕ} (hn : 0 < n) : panelPoint a b n n = b := by
  unfold panelPoint panelStep
  have hN : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_mul_cancel₀ _ hN]
  ring

theorem panelPoint_mem {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : j ≤ n) :
    panelPoint a b n j ∈ Icc a b := by
  unfold panelPoint
  have hs : 0 ≤ panelStep a b n := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
  refine ⟨le_add_of_nonneg_right (mul_nonneg hs (Nat.cast_nonneg _)),?_⟩
  have H := mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ n by exact_mod_cast hj) hs
  have h := panelPoint_last a b hn
  unfold panelPoint at h
  linarith only [H,h]

theorem panelNode_mem {a b : ℝ} (hab : a ≤ b) {n j : ℕ} (hn : 0 < n) (hj : j < n)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    panelCenter a b n j+panelStep a b n/2*x ∈ Icc a b := by
  have hs : 0 ≤ panelStep a b n/2 :=
    div_nonneg (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)) (by norm_num)
  have L := mul_le_mul_of_nonneg_left hx.1 hs
  have R := mul_le_mul_of_nonneg_left hx.2 hs
  have h0 := (panelPoint_mem hab hn (Nat.le_of_lt hj)).1
  have h1 := (panelPoint_mem hab hn hj).2
  rw [panelPoint_center] at h0
  rw [panelPoint_succ_center] at h1
  constructor <;> linarith only [L,R,h0,h1]

def HasPanelExtension (g : ℝ → ℝ) (c h M : ℝ) : Prop :=
  ∃ (r : ℝ≥0) (F : ℂ → ℂ), 0 < r ∧ h/(r:ℝ) ≤ 9/20 ∧
    DiffContOnCl ℂ F (Metric.ball (c:ℂ) r) ∧
    (∀ z ∈ Metric.sphere (c:ℂ) r, ‖F z‖ ≤ M) ∧
    (∀ y ∈ Icc (c-h) (c+h), g y = (F (y:ℂ)).re)

theorem compositePanelRule_error {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    {n : ℕ} (hn : 0 < n) {g : ℝ → ℝ} (hg : Continuous g)
    (hE : ∀ j < n, HasPanelExtension g (panelCenter a b n j) (panelStep a b n/2) M) :
    |(∫ x in a..b, g x)-compositePanelRule a b n g| ≤ (b-a)*M/(2*10^13) := by
  have hs : 0 ≤ panelStep a b n/2 :=
    div_nonneg (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)) (by norm_num)
  have hLoc (j : ℕ) (hj : j < n) :
      |(∫ x in panelPoint a b n j..panelPoint a b n (j+1), g x) -
        affinePanelRule (panelCenter a b n j) (panelStep a b n/2) g| ≤
        (panelStep a b n/2)*M/10^13 := by
    obtain ⟨r,F,hr,hR,hF,hC,hgF⟩ := hE j hj
    rw [panelPoint_center a b n j,panelPoint_succ_center]
    exact affinePanelRule_error_analytic hr hs hR hM hF hC hg hgF
  have hI := intervalIntegral.sum_integral_adjacent_intervals
    (a := panelPoint a b n) (μ := volume) (n := n) (fun j _ ↦ hg.intervalIntegrable _ _)
  rw [panelPoint_first,panelPoint_last a b hn] at hI
  rw [← hI, compositePanelRule,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun j hj ↦
    hLoc j (Finset.mem_range.mp hj)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,panelStep]
  have hN : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

#print axioms compositePanelRule_error
end
end MathProofs.SequentialRobustLearning
