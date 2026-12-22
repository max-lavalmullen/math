import MathProofs.EqualMeansIntegrable.ExactStageRatio
import Mathlib.Analysis.SpecificLimits.Basic
namespace OrderValue
open MeasureTheory Filter Topology
noncomputable section

theorem lipschitz_test_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hm : Measurable X)
    (hi : Integrable X P) (f : ℝ → ℝ) (lip : ∀ x y, |f x-f y|≤|x-y|) :
    Integrable (fun ω => f (X ω)) P := by
  have hf : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using lip x y
  have B : Integrable (fun ω => |X ω|+|f 0|) P := hi.abs.add (integrable_const _)
  apply B.mono' (hf.continuous.measurable.comp hm).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  change |f (X ω)|≤|X ω|+|f 0|
  have H := abs_sub_le (f (X ω)) (f 0) 0
  rw [sub_zero,sub_zero] at H
  have L := lip (X ω) 0
  rw [sub_zero] at L
  linarith only [H,L]

theorem real_tendsto_of_test_error {u v E : ℕ → ℝ} {a : ℝ}
    (h : Tendsto v atTop (𝓝 a)) (e : Tendsto E atTop (𝓝 0))
    (err : ∀ i, |u i-v i|≤E i) : Tendsto u atTop (𝓝 a) := by
  have D := squeeze_zero (fun i => abs_nonneg (u i-v i)) err e
  have H : Tendsto (fun i => u i-v i) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq,sub_zero] using D
  simpa only [sub_add_cancel,zero_add] using H.add h

/-- Extends the published finite-law marginal extremizer theorem to arbitrary
unit-mean integrable sequences, preserving their exact sorted continuation values. -/
theorem equal_integrable_extremizers_bulk_middle
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : ℕ → Ω → ℝ) (Y : ℕ → Ξ → ℝ) (Z : ℕ → Γ → ℝ)
    (hx : ∀ i, Measurable (X i)) (hy : ∀ i, Measurable (Y i)) (hz : ∀ i, Measurable (Z i))
    (ix : ∀ i, Integrable (X i) P) (iy : ∀ i, Integrable (Y i) Q) (iz : ∀ i, Integrable (Z i) S)
    (px : ∀ i ω, 0≤X i ω) (py : ∀ i ω, 0≤Y i ω) (pz : ∀ i ω, 0≤Z i ω)
    (mx : ∀ i, ∫ ω,X i ω ∂P=1) (my : ∀ i, ∫ ω,Y i ω ∂Q=1)
    (mz : ∀ i, ∫ ω,Z i ω ∂S=1)
    (xy : ∀ i, integralStage P (X i) 1 ≤ integralStage Q (Y i) 1)
    (yz : ∀ i, integralStage Q (Y i) 1 ≤ integralStage S (Z i) 1)
    (lim : Tendsto (fun i => hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))/
      rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))) atTop
      (𝓝 ((26+8*Real.sqrt 34)/75))) :
    Tendsto (fun i => ∫ ω,|X i ω-1| ∂P) atTop (𝓝 0) ∧
    (∀ f : ℝ → ℝ, (∀ s t, |f s-f t|≤|s-t|) →
      Tendsto (fun i => ∫ ω,f (Y i ω) ∂Q) atTop
      (𝓝 (equalFrontierC/(2+equalFrontierC)*f 0+(1-equalFrontierC/(2+equalFrontierC))*f (1+equalFrontierC/2)))) ∧
    ∀ f : ℝ → ℝ, (∀ s t, |f s-f t|≤|s-t|) → (∀ s, |f s|≤1) →
      Tendsto (fun i => ∫ ω,f (Z i ω) ∂S) atTop
        (𝓝 (equalFrontierC*f 0+(1-equalFrontierC)*f (1+equalFrontierC/(2+equalFrontierC)/2))) := by
  let e (i : ℕ) : ℝ := 1/((i:ℝ)+1)
  have ep (i : ℕ) : 0<e i := by dsimp [e]; positivity
  have el : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose n A am av a a' atest using fun i => unit_law_approx_exact_stage P (X i) (hx i) (ix i) (px i) (mx i) (ep i)
  choose m B bm bv b b' btest using fun i => unit_law_approx_exact_stage Q (Y i) (hy i) (iy i) (py i) (my i) (ep i)
  choose k C cm cv c c' ctest using fun i => unit_law_approx_exact_stage S (Z i) (hz i) (iz i) (pz i) (mz i) (ep i)
  have ab (i : ℕ) : stop (A i) 1≤stop (B i) 1 := by rw [av i,bv i]; exact xy i
  have bc (i : ℕ) : stop (B i) 1≤stop (C i) 1 := by rw [bv i,cv i]; exact yz i
  have er (i : ℕ) :
      |hF (stop (A i)) (stop (B i)) (stop (C i))/rF (stop (A i)) (stop (B i)) (stop (C i))-
      hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))/
      rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))|≤12*e i := by
    exact unit_stage_approx_ratio _ _ _ _ _ _
      (finite_unitStage (A i) (am i)) (finite_unitStage (B i) (bm i)) (finite_unitStage (C i) (cm i))
      (integral_unitStage P (X i) (ix i) (px i) (mx i))
      (integral_unitStage Q (Y i) (iy i) (py i) (my i))
      (integral_unitStage S (Z i) (iz i) (pz i) (mz i))
      (ep i).le (a' i) (b' i) (c' i) (a i) (b i) (c i)
  have el12 : Tendsto (fun i => 12*e i) atTop (𝓝 0) := by simpa only [mul_zero] using el.const_mul 12
  have lim' := real_tendsto_of_test_error lim el12 er
  have bulk := equal_verified_extremizers_bulk A B C am bm cm ab bc lim'
  have middle := equal_verified_extremizers_middle A B C am bm cm ab bc lim'
  refine ⟨?_,?_,?_⟩
  · apply real_tendsto_of_test_error bulk.1 el
    intro i
    exact atest i (fun x => |x-1|) ((ix i).sub (integrable_const 1)).abs
      (fun s t => by simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (s-1) (t-1))
  · intro f lip
    apply real_tendsto_of_test_error (middle f lip) el
    intro i
    exact btest i f (lipschitz_test_integrable Q (hy i) (iy i) f lip) lip
  · intro f lip bounded
    apply real_tendsto_of_test_error (bulk.2 f lip bounded) el
    intro i
    exact ctest i f (lipschitz_test_integrable S (hz i) (iz i) f lip) lip

#print axioms lipschitz_test_integrable
#print axioms real_tendsto_of_test_error
#print axioms equal_integrable_extremizers_bulk_middle
end
end OrderValue
