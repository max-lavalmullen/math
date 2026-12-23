import MathProofs.EqualMeansIntegrable.IntegrableEscape
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace OrderValue
open MeasureTheory Filter Topology
noncomputable section

def intHinge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (r : ℝ) := ∫ ω,max (X ω-r) 0 ∂P

theorem intTailMean_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : Ω → ℝ} (hm : Measurable X) (hi : Integrable X P) (r : ℝ) :
    Integrable (fun ω => if r<X ω then X ω else 0) P :=
  hi.indicator (measurableSet_lt measurable_const hm)

theorem intTailMean_antitone {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : Ω → ℝ} (hm : Measurable X) (hi : Integrable X P)
    (hn : ∀ ω, 0≤X ω) : Antitone (intTailMean P X) := by
  intro s t H
  exact integral_mono (intTailMean_integrable P hm hi t) (intTailMean_integrable P hm hi s)
    (fun ω => by
      by_cases h : t<X ω
      · rw [if_pos h,if_pos (lt_of_le_of_lt H h)]
      · rw [if_neg h]; split_ifs
        · exact hn ω
        · exact le_rfl)

theorem intTailMean_nat_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : Ω → ℝ} (hm : Measurable X) (hi : Integrable X P)
    (hn : ∀ ω, 0≤X ω) :
    Tendsto (fun n : ℕ => intTailMean P X n) atTop (𝓝 0) := by
  have H := tendsto_integral_of_dominated_convergence (μ := P) (F := fun n ω => if (n:ℝ)<X ω then X ω else 0)
    (f := fun _ => (0:ℝ)) X (fun n => (intTailMean_integrable P hm hi n).1) hi ?_ ?_
  · simpa only [integral_zero] using H
  · intro n
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    split_ifs
    · rw [abs_of_nonneg (hn ω)]
    · simpa only [abs_zero] using hn ω
  · filter_upwards with ω
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (X ω)] with n hn'
    simp [not_lt_of_ge hn']

theorem tailMean_le_two_hinge {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hm : Measurable X)
    (hi : Integrable X P) (_hn : ∀ ω, 0≤X ω) {R : ℝ} (R0 : 0≤R) :
    intTailMean P X (2*R)≤2*intHinge P X R := by
  have F := lipschitz_test_integrable P hm hi (fun x => max (x-R) 0)
    (fun x y => by simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (x-R) (y-R) 0)
  have H := integral_mono (intTailMean_integrable P hm hi (2*R)) (F.const_mul 2)
    (fun ω => ?_)
  · simpa only [integral_const_mul] using H
  · change (if 2*R<X ω then X ω else 0)≤2*max (X ω-R) 0
    by_cases h : 2*R<X ω
    · rw [if_pos h,max_eq_left (by linarith : 0≤X ω-R)]
      linarith
    · rw [if_neg h]
      exact mul_nonneg (by norm_num) (le_max_right _ _)

theorem uniform_tail_of_hinge_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) P)
    (hn : ∀ i ω, 0≤X i ω) {R : ℝ} (R0 : 0≤R)
    (lim : Tendsto (fun i => intHinge P (X i) R) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0<δ → ∃ K : ℝ, ∀ i, intTailMean P (X i) K≤δ := by
  intro δ d0
  have E := (tendsto_order.1 lim).2 _ (show 0<δ/2 by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 E
  have earlier (n : ℕ) : ∃ K : ℝ, ∀ i<n, intTailMean P (X i) K≤δ := by
    induction n with
    | zero => exact ⟨0,fun i h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ n ih =>
      obtain ⟨K,hK⟩ := ih
      have T := intTailMean_nat_tendsto_zero P (hm n) (hi n) (hn n)
      obtain ⟨j,hj⟩ := ((tendsto_order.1 T).2 δ d0).exists
      refine ⟨max K j,?_⟩
      intro i ii
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ii) with l | eq
      · exact (intTailMean_antitone P (hm i) (hi i) (hn i) (le_max_left _ _)).trans (hK i l)
      · subst i
        exact (intTailMean_antitone P (hm n) (hi n) (hn n) (le_max_right _ _)).trans hj.le
  obtain ⟨K,hK⟩ := earlier N
  refine ⟨max K (2*R),?_⟩
  intro i
  by_cases h : i<N
  · exact (intTailMean_antitone P (hm i) (hi i) (hn i) (le_max_left _ _)).trans (hK i h)
  · have H := tailMean_le_two_hinge P (hm i) (hi i) (hn i) R0
    have H2 := hN i (le_of_not_gt h)
    exact (intTailMean_antitone P (hm i) (hi i) (hn i) (le_max_right _ _)).trans (by linarith only [H,H2])

theorem first_uniform_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) P) (hn : ∀ i ω, 0≤X i ω)
    (lim : Tendsto (fun i => ∫ ω,|X i ω-1| ∂P) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0<δ → ∃ K : ℝ, ∀ i, intTailMean P (X i) K≤δ := by
  apply uniform_tail_of_hinge_limit P X hm hi hn (R:=1) (by norm_num)
  apply squeeze_zero _ _ lim
  · intro i
    exact integral_nonneg (fun _ => le_max_right _ _)
  · intro i
    have F := lipschitz_test_integrable P (hm i) (hi i) (fun x => max (x-1) 0)
      (fun x y => by simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (x-1) (y-1) 0)
    exact integral_mono F ((hi i).sub (integrable_const 1)).abs
      (fun ω => max_le (le_abs_self _) (abs_nonneg _))

theorem middle_uniform_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable (Y i)) (hi : ∀ i, Integrable (Y i) P) (hn : ∀ i ω, 0≤Y i ω)
    (lim : ∀ f : ℝ → ℝ, (∀ s t, |f s-f t|≤|s-t|) →
      Tendsto (fun i => ∫ ω,f (Y i ω) ∂P) atTop
      (𝓝 (equalFrontierC/(2+equalFrontierC)*f 0+(1-equalFrontierC/(2+equalFrontierC))*f (1+equalFrontierC/2)))) :
    ∀ δ : ℝ, 0<δ → ∃ K : ℝ, ∀ i, intTailMean P (Y i) K≤δ := by
  apply uniform_tail_of_hinge_limit P Y hm hi hn (R:=2) (by norm_num)
  have T := lim (fun x => max (x-2) 0)
    (fun x y => by simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (x-2) (y-2) 0)
  have E : 1+equalFrontierC/2-2≤0 := by linarith [equalFrontier_c_range.2]
  simpa only [max_eq_right (by norm_num : (0:ℝ)-2≤0),max_eq_right E,mul_zero,add_zero] using T

theorem high_not_uniform_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable (Z i)) (hi : ∀ i, Integrable (Z i) P) (hn : ∀ i ω, 0≤Z i ω)
    (lim : ∀ R≥2, Tendsto (fun i => intTailMean P (Z i) R) atTop (𝓝 ((19-2*Real.sqrt 34)/10))) :
    ¬ (∀ δ : ℝ, 0<δ → ∃ K : ℝ, ∀ i, intTailMean P (Z i) K≤δ) := by
  intro H
  let c := (19-2*Real.sqrt 34)/10
  have cp : 0<c := by dsimp [c]; rw [←equal_sharp_escape_mass_closed]; exact equal_sharp_escape_mass_positive
  obtain ⟨K,hK⟩ := H (c/2) (by positivity)
  have h := lim (max K 2) (le_max_right _ _)
  change Tendsto (fun i => intTailMean P (Z i) (max K 2)) atTop (𝓝 c) at h
  have E := (tendsto_order.1 h).1 (c/2) (by linarith)
  obtain ⟨i,ii⟩ := E.exists
  have C := (intTailMean_antitone P (hm i) (hi i) (hn i) (le_max_left K 2)).trans (hK i)
  exact (not_lt_of_ge C) ii

#print axioms intTailMean_nat_tendsto_zero
#print axioms uniform_tail_of_hinge_limit
#print axioms first_uniform_tail
#print axioms middle_uniform_tail
#print axioms high_not_uniform_tail
end
end OrderValue
