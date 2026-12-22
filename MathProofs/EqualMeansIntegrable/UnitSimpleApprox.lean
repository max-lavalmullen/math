import MathProofs.OrderValueLimit
import MathProofs.EqualMeansFrontier.EqualMeansBulkTest

namespace OrderValue
open MeasureTheory
noncomputable section

/-- Positive simple approximants can be normalized to unit mean without
losing more than twice their L1 approximation accuracy. -/
theorem unit_simple_approx {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hm : Measurable X) (hi : Integrable X P) (hn : ∀ ω, 0 ≤ X ω)
    (hm1 : ∫ ω, X ω ∂P = 1) {e : ℝ} (he : 0 < e) :
    ∃ S : SimpleFunc Ω ℝ, (∀ ω, 0 ≤ S ω) ∧
      (∫ ω, S ω ∂P) = 1 ∧ (∫ ω, |S ω-X ω| ∂P) < e := by
  let a := fun n => SimpleFunc.approxOn X hm (Set.range X ∪ {0}) 0 (by simp) n
  have C : Filter.Tendsto (fun n => ∫ ω, |a n ω-X ω| ∂P) Filter.atTop (nhds 0) := by
    simpa only [Real.norm_eq_abs] using tendsto_integral_norm_approxOn_sub hm hi
  have hsmall : 0 < min (e/2) (1/2) := lt_min (by positivity) (by norm_num)
  obtain ⟨n, N⟩ := (C.eventually (gt_mem_nhds hsmall)).exists
  let T := a n
  have hs (ω : Ω) : 0 ≤ T ω := by
    rcases SimpleFunc.approxOn_mem hm (show (0:ℝ) ∈ Set.range X ∪ {0} by simp) n ω with h | h
    · obtain ⟨i, hi⟩ := h
      change X i = T ω at hi
      rw [←hi]; exact hn i
    · have E : T ω = 0 := h
      rw [E]
  have hI := T.integrable_of_isFiniteMeasure (μ := P)
  let m := ∫ ω, T ω ∂P
  have herr : |m-1| ≤ ∫ ω, |T ω-X ω| ∂P := by
    rw [←hm1, ←integral_sub hI hi]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun ω => T ω-X ω) (μ := P)
  have hehalf : (∫ ω, |T ω-X ω| ∂P) < e/2 := lt_of_lt_of_le N (min_le_left _ _)
  have hhalf : (∫ ω, |T ω-X ω| ∂P) < 1/2 := lt_of_lt_of_le N (min_le_right _ _)
  have hmpos : 0 < m := by linarith only [neg_le_abs (m-1),herr,hhalf]
  let S := T.map (fun x => m⁻¹*x)
  have hS (ω : Ω) : S ω = m⁻¹*T ω := rfl
  have hSI := S.integrable_of_isFiniteMeasure (μ := P)
  have hnon (ω : Ω) : 0 ≤ S ω := by rw [hS]; exact mul_nonneg (inv_nonneg.mpr hmpos.le) (hs ω)
  have hmean : (∫ ω, S ω ∂P)=1 := by
    simp only [hS,integral_const_mul]
    change m⁻¹*m=1
    exact inv_mul_cancel₀ hmpos.ne'
  have hscale : (∫ ω, |S ω-T ω| ∂P)=|1-m| := by
    have H (ω : Ω) : |S ω-T ω|=|m⁻¹-1| *T ω := by
      rw [hS,show m⁻¹*T ω-T ω=(m⁻¹-1)*T ω by ring,abs_mul,abs_of_nonneg (hs ω)]
    simp only [H,integral_const_mul]
    change |m⁻¹-1| *m=|1-m|
    calc
      |m⁻¹-1| * m = |m⁻¹-1| * |m| := by rw [abs_of_nonneg hmpos.le]
      _ = |(m⁻¹-1)*m| := (abs_mul _ _).symm
      _ = |1-m| := by rw [sub_mul, inv_mul_cancel₀ hmpos.ne', one_mul]
  refine ⟨S,hnon,hmean,?_⟩
  have htri := integral_mono (hSI.sub hi).abs ((hSI.sub hI).abs.add (hI.sub hi).abs)
    (fun ω => abs_sub_le (S ω) (T ω) (X ω))
  change (∫ ω, |S ω-X ω| ∂P) ≤ (∫ ω, |S ω-T ω| + |T ω-X ω| ∂P) at htri
  have hA : Integrable (fun ω => |S ω-T ω|) P := (hSI.sub hI).abs
  have hB : Integrable (fun ω => |T ω-X ω|) P := (hI.sub hi).abs
  rw [integral_add hA hB] at htri
  change (∫ ω, |S ω-X ω| ∂P) ≤ (∫ ω, |S ω-T ω| ∂P)+(∫ ω, |T ω-X ω| ∂P) at htri
  rw [hscale,abs_sub_comm 1 m] at htri
  linarith only [htri,herr,hehalf]

/-- A nonnegative simple random variable gives a finite law with exactly
the same integral for every real-valued test function. -/
theorem simple_law_all_tests {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : SimpleFunc Ω ℝ)
    (hn : ∀ ω, 0 ≤ S ω) :
    ∃ (n : ℕ) (L : Law n), ∀ f : ℝ → ℝ,
      (∫ ω, f (S ω) ∂P) = lawTest L f := by
  classical
  let ii := (Fintype.equivFin ↥S.range).symm
  let wt := fun x : ℝ => P.real (S ⁻¹' {x})
  have pu : P.real Set.univ = 1 := by simp [measureReal_def]
  have massSum : ∑ x ∈ S.range, wt x = 1 := by
    rw [show (∑ x ∈ S.range, wt x) = P.real (S ⁻¹' ↑S.range) from
      sum_measureReal_preimage_singleton _ (fun y _ => S.measurableSet_fiber y)]
    rw [SimpleFunc.coe_range, Set.preimage_range, pu]
  have sumRule (g : ℝ → ℝ) :
      (∑ i, g (ii i).val) = ∑ x ∈ S.range, g x := by
    calc
      (∑ i, g (ii i).val) = ∑ x : ↥S.range, g x.val :=
        Fintype.sum_equiv ii _ _ (fun _ => rfl)
      _ = _ := Finset.sum_coe_sort S.range g
  let L : Law (Fintype.card ↥S.range) := {
    x := fun i => (ii i).val
    p := fun i => wt (ii i).val
    xp := fun i => by
      obtain ⟨ω, hω⟩ := SimpleFunc.mem_range.mp (ii i).property
      rw [← hω]; exact hn ω
    pp := fun i => ENNReal.toReal_nonneg
    mass := (sumRule wt).trans massSum }
  refine ⟨_, L, fun f => ?_⟩
  let c := f 0
  let g := fun x : ℝ => f x-c
  have hS := S.integrable_of_isFiniteMeasure (μ := P)
  let T := S.map g
  have hT := T.integrable_of_isFiniteMeasure (μ := P)
  have heq : (fun ω => f (S ω)) = fun ω => T ω+c := by
    funext ω; change f (S ω) = f (S ω)-c+c; ring
  rw [heq, integral_add hT (integrable_const c), integral_const, pu, one_smul,
    ← T.integral_eq_integral hT]
  change (S.map g).integral P+c = ∑ i, wt (ii i).val*f (ii i).val
  rw [S.map_integral g hS (sub_self c), sumRule (fun x => wt x * f x)]
  simp only [smul_eq_mul, g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change (∑ x ∈ S.range, wt x * f x) - (∑ x ∈ S.range, wt x) * c + c = _
  rw [massSum]
  ring

theorem unit_law_approx_all_tests {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hm : Measurable X) (hi : Integrable X P) (hn : ∀ ω, 0 ≤ X ω)
    (hm1 : ∫ ω, X ω ∂P = 1) {e : ℝ} (he : 0 < e) :
    ∃ (n : ℕ) (L : Law n), mu L=1 ∧
      stageLE (integralStage P X) (stop L) e ∧
      stageLE (stop L) (integralStage P X) e ∧
      ∀ f : ℝ → ℝ, Integrable (fun ω => f (X ω)) P →
        (∀ x y, |f x-f y| ≤ |x-y|) →
        |(∫ ω, f (X ω) ∂P)-lawTest L f| ≤ e := by
  obtain ⟨S,hs,hmS,err⟩ := unit_simple_approx P X hm hi hn hm1 he
  obtain ⟨n,L,tests⟩ := simple_law_all_tests P S hs
  have hI := S.integrable_of_isFiniteMeasure (μ := P)
  have hmu : mu L = 1 := by
    have H := tests id
    change (∫ ω, S ω ∂P)=mu L at H
    exact H.symm.trans hmS
  have hstage : integralStage P S=stop L := funext (fun t => tests (fun x => max x t))
  refine ⟨n,L,hmu,?_,?_,?_⟩
  · rw [←hstage]
    apply integral_stageLE P hi hI
    simpa only [abs_sub_comm] using err.le
  · rw [←hstage]
    exact integral_stageLE P hI hi err.le
  · intro f hf lip
    rw [←tests f]
    have hsI : Integrable (fun ω => f (S ω)) P :=
      (S.map f).integrable_of_isFiniteMeasure
    rw [←integral_sub hf hsI]
    calc
      |∫ ω, f (X ω)-f (S ω) ∂P| ≤ ∫ ω, |f (X ω)-f (S ω)| ∂P := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun ω => f (X ω)-f (S ω)) (μ := P)
      _ ≤ ∫ ω, |S ω-X ω| ∂P := integral_mono (hf.sub hsI).abs (hI.sub hi).abs
        (fun ω => by simpa only [abs_sub_comm (X ω) (S ω)] using lip (X ω) (S ω))
      _ ≤ e := err.le

/-- A two-sided approximation of each continuation function controls both
information-pattern payoffs, not just their ratio or their means. -/
theorem stage_approx_payoff_errors (F G J F' G' J' : ℝ → ℝ)
    {e f g : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (a : stageLE F F' e) (b : stageLE G G' f) (c : stageLE J J' g)
    (a' : stageLE F' F e) (b' : stageLE G' G f) (c' : stageLE J' J g) :
    |hF F G J-hF F' G' J'| ≤ e+f+g ∧
    |rF F G J-rF F' G' J'| ≤ e+f+g := by
  constructor
  · rw [abs_le]
    constructor
    · linarith only [hF_le he hf hg a' b' c']
    · linarith only [hF_le he hf hg a b c]
  · rw [abs_le]
    constructor
    · linarith only [rF_le he hf hg a' b' c']
    · linarith only [rF_le he hf hg a b c]

#print axioms stage_approx_payoff_errors
#print axioms unit_simple_approx
#print axioms simple_law_all_tests
#print axioms unit_law_approx_all_tests
end
end OrderValue
