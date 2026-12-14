import MathProofs.WassersteinVerticalProduct

/-! The nonzero scalar trace is bounded on product strips. -/
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem vertical_trace_smooth_product {F G : X × ℝ → ℝ} {B : Set X} {T : ℝ}
    (hT : 0 < T) (hB : MeasurableSet B)
    (hf : MemLp F 2 ν) (hg : MemLp G 2 ν)
    (meas : AEStronglyMeasurable (fun x ↦ F (x,0)) (μ.restrict B))
    (smooth : ∀ x ∈ B, ContDiff ℝ 1 (fun t ↦ F (x,t)))
    (dF : ∀ x ∈ B, ∀ t, deriv (fun s ↦ F (x,s)) t = G (x,t)) :
    MemLp (fun x ↦ F (x,0)) 2 (μ.restrict B) ∧
    (∫ x in B, (F (x,0))^2 ∂μ) ≤
      (2/T) * (∫ z in B ×ˢ Ioc 0 T, (F z)^2 ∂ν) +
        2*T * (∫ z in B ×ˢ Ioc 0 T, (G z)^2 ∂ν) := by
  let ρ := μ.restrict B
  let σ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have sqF : Integrable (fun z ↦ (F z)^2) ν := by
    simpa [Real.norm_eq_abs,sq_abs] using hf.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have sqG : Integrable (fun z ↦ (G z)^2) ν := by
    simpa [Real.norm_eq_abs,sq_abs] using hg.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have IF : Integrable (fun z ↦ (F z)^2) (ρ.prod σ) := by
    change Integrable _ ((μ.restrict B).prod ((volume : Measure ℝ).restrict (Ioc 0 T)))
    rw [Measure.prod_restrict]
    exact sqF.integrableOn
  have IG : Integrable (fun z ↦ (G z)^2) (ρ.prod σ) := by
    change Integrable _ ((μ.restrict B).prod ((volume : Measure ℝ).restrict (Ioc 0 T)))
    rw [Measure.prod_restrict]
    exact sqG.integrableOn
  have IR := (IF.integral_prod_left.const_mul (2/T)).add (IG.integral_prod_left.const_mul (2*T))
  have P : ∀ᵐ x ∂ρ, (F (x,0))^2 ≤
      (2/T) * (∫ t, (F (x,t))^2 ∂σ) + 2*T * (∫ t, (G (x,t))^2 ∂σ) := by
    apply (ae_restrict_iff' hB).2
    exact Eventually.of_forall fun x hx ↦ by
      simpa only [dF x hx, intervalIntegral.integral_of_le hT.le] using
        vertical_trace_bound (smooth x hx) hT
  have IT : Integrable (fun x ↦ (F (x,0))^2) ρ :=
    IR.mono' (meas.pow 2) (P.mono fun x hx ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hx)
  refine ⟨(memLp_two_iff_integrable_sq meas).2 IT,?_⟩
  change (∫ x, (F (x,0))^2 ∂ρ) ≤
      (2/T) * (∫ z, (F z)^2 ∂((ν).restrict (B ×ˢ Ioc 0 T))) +
        2*T * (∫ z, (G z)^2 ∂((ν).restrict (B ×ˢ Ioc 0 T)))
  rw [← Measure.prod_restrict, integral_prod _ IF, integral_prod _ IG, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (IF.integral_prod_left.const_mul _) (IG.integral_prod_left.const_mul _)]
  exact integral_mono_ae IT IR P


theorem vertical_trace_smooth_distance {F G P Q : X × ℝ → ℝ} {B : Set X} {T : ℝ}
    (hT : 0 < T) (hB : MeasurableSet B)
    (hf : MemLp F 2 ν) (hg : MemLp G 2 ν) (hp : MemLp P 2 ν) (hq : MemLp Q 2 ν)
    (mf : MemLp (fun x ↦ F (x,0)) 2 (μ.restrict B))
    (mp : MemLp (fun x ↦ P (x,0)) 2 (μ.restrict B))
    (sF : ∀ x ∈ B, ContDiff ℝ 1 (fun t ↦ F (x,t)))
    (sP : ∀ x ∈ B, ContDiff ℝ 1 (fun t ↦ P (x,t)))
    (dF : ∀ x ∈ B, ∀ t, deriv (fun s ↦ F (x,s)) t = G (x,t))
    (dP : ∀ x ∈ B, ∀ t, deriv (fun s ↦ P (x,s)) t = Q (x,t)) :
    dist (mf.toLp _) (mp.toLp _) ^ 2 ≤
      (2/T) * dist (hf.toLp _) (hp.toLp _) ^ 2 +
        2*T * dist (hg.toLp _) (hq.toLp _) ^ 2 := by
  have D (x : X) (hx : x ∈ B) (t : ℝ) :
      deriv (fun s ↦ F (x,s) - P (x,s)) t = G (x,t) - Q (x,t) := by
    change deriv ((fun t ↦ F (x,t)) - (fun t ↦ P (x,t))) t = _
    rw [deriv_sub ((sF x hx).differentiable (by decide) t)
          ((sP x hx).differentiable (by decide) t), dF x hx, dP x hx]
  have R := (vertical_trace_smooth_product hT hB (hf.sub hp) (hg.sub hq)
    (mf.sub mp).1 (fun x hx ↦ (sF x hx).sub (sP x hx)) D).2
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,← MemLp.toLp_sub,← MemLp.toLp_sub,← MemLp.toLp_sub,
    w_l2_norm_sq,w_l2_norm_sq,w_l2_norm_sq]
  simp only [Real.norm_eq_abs,sq_abs]
  have H {a : X × ℝ → ℝ} (ma : MemLp a 2 ν) :
      (∫ z in B ×ˢ Ioc 0 T, (a z)^2 ∂ν) ≤ ∫ z, (a z)^2 ∂ν := by
    have ha : Integrable (fun z ↦ (a z)^2) ν := by
      simpa [Real.norm_eq_abs,sq_abs] using ma.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
    exact setIntegral_le_integral ha (Eventually.of_forall fun _ ↦ sq_nonneg _)
  exact R.trans (add_le_add
    (mul_le_mul_of_nonneg_left (H (hf.sub hp)) (div_nonneg (by norm_num) hT.le))
    (mul_le_mul_of_nonneg_left (H (hg.sub hq)) (by positivity)))

theorem vertical_trace_exists_L2_limit {B : Set X} {T : ℝ}
    (hT : 0 < T) (hB : MeasurableSet B)
    {F G : ℕ → X × ℝ → ℝ} (hf : ∀ n, MemLp (F n) 2 ν) (hg : ∀ n, MemLp (G n) 2 ν)
    {u v : Lp ℝ 2 ν}
    (fL : Tendsto (fun n ↦ (hf n).toLp (F n)) atTop (𝓝 u))
    (gL : Tendsto (fun n ↦ (hg n).toLp (G n)) atTop (𝓝 v))
    (meas : ∀ n, AEStronglyMeasurable (fun x ↦ F n (x,0)) (μ.restrict B))
    (smooth : ∀ n x, x ∈ B → ContDiff ℝ 1 (fun t ↦ F n (x,t)))
    (dF : ∀ n x, x ∈ B → ∀ t, deriv (fun s ↦ F n (x,s)) t = G n (x,t)) :
    ∃ (m : ∀ n, MemLp (fun x ↦ F n (x,0)) 2 (μ.restrict B))
      (a : Lp ℝ 2 (μ.restrict B)), Tendsto (fun n ↦ (m n).toLp _) atTop (𝓝 a) := by
  let m (n : ℕ) := (vertical_trace_smooth_product hT hB (hf n) (hg n)
    (meas n) (smooth n) (dF n)).1
  let A (n : ℕ) := (m n).toLp (fun x ↦ F n (x,0))
  have H (i j : ℕ) := vertical_trace_smooth_distance hT hB
    (hf i) (hg i) (hf j) (hg j) (m i) (m j) (smooth i) (smooth j) (dF i) (dF j)
  refine ⟨m,?_⟩
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let C := 2/T + 2*T + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let δ := min 1 (ε^2/C)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by positivity) hC)
  obtain ⟨i, hi⟩ := Metric.cauchySeq_iff.mp fL.cauchySeq δ hδ
  obtain ⟨j, hj⟩ := Metric.cauchySeq_iff.mp gL.cauchySeq δ hδ
  refine ⟨max i j, fun k hk l hl ↦ ?_⟩
  have hf' := hi k ((le_max_left _ _).trans hk) l ((le_max_left _ _).trans hl)
  have hg' := hj k ((le_max_right _ _).trans hk) l ((le_max_right _ _).trans hl)
  have sf : dist ((hf k).toLp (F k)) ((hf l).toLp (F l)) ^ 2 ≤ δ := by
    exact (pow_le_pow_left₀ dist_nonneg hf'.le 2).trans
      (by nlinarith [min_le_left (1:ℝ) (ε^2/C), mul_nonneg hδ.le (sub_nonneg.mpr (min_le_left (1:ℝ) (ε^2/C)))])
  have sg : dist ((hg k).toLp (G k)) ((hg l).toLp (G l)) ^ 2 ≤ δ := by
    exact (pow_le_pow_left₀ dist_nonneg hg'.le 2).trans
      (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr (min_le_left (1:ℝ) (ε^2/C)))])
  have P := (H k l).trans (add_le_add
    (mul_le_mul_of_nonneg_left sf (div_nonneg (by norm_num) hT.le))
    (mul_le_mul_of_nonneg_left sg (by positivity)))
  have Q : δ*C ≤ ε^2 := (le_div_iff₀ hC).1 (min_le_right _ _)
  change dist (A k) (A l) ^ 2 ≤ (2/T)*δ + 2*T*δ at P
  have R : dist (A k) (A l) ^ 2 < ε^2 := by dsimp [C] at Q; nlinarith
  exact lt_of_not_ge fun h ↦ (not_le_of_gt R) (pow_le_pow_left₀ hε.le h 2)

theorem vertical_trace_L2_limit_bound {B : Set X} {T : ℝ}
    (hT : 0 < T) (hB : MeasurableSet B)
    {F G : ℕ → X × ℝ → ℝ} (hf : ∀ n, MemLp (F n) 2 ν) (hg : ∀ n, MemLp (G n) 2 ν)
    {u v : Lp ℝ 2 ν}
    (fL : Tendsto (fun n ↦ (hf n).toLp (F n)) atTop (𝓝 u))
    (gL : Tendsto (fun n ↦ (hg n).toLp (G n)) atTop (𝓝 v))
    (h : ∀ n, MemLp (fun x ↦ F n (x,0)) 2 (μ.restrict B))
    {a : Lp ℝ 2 (μ.restrict B)}
    (aL : Tendsto (fun n ↦ (h n).toLp _) atTop (𝓝 a))
    (smooth : ∀ n x, x ∈ B → ContDiff ℝ 1 (fun t ↦ F n (x,t)))
    (dF : ∀ n x, x ∈ B → ∀ t, deriv (fun s ↦ F n (x,s)) t = G n (x,t)) :
    ‖a‖^2 ≤
      (2/T) * (∫ z in B ×ˢ Ioc 0 T, (u z)^2 ∂ν) +
      2*T * (∫ z in B ×ˢ Ioc 0 T, (v z)^2 ∂ν) := by
  let S := B ×ˢ Ioc 0 T
  have hS : MeasurableSet S := hB.prod measurableSet_Ioc
  have P (n : ℕ) : ‖(h n).toLp _‖^2 ≤
      (2/T) * ‖vectorLpCut hS ((hf n).toLp (F n))‖^2 +
      2*T * ‖vectorLpCut hS ((hg n).toLp (G n))‖^2 := by
    rw [w_l2_norm_sq,w_vertical_cut_norm_sq,w_vertical_cut_norm_sq]
    simp only [Real.norm_eq_abs,sq_abs]
    have f : ∀ᵐ z ∂((ν).restrict S), (hf n).toLp (F n) z = F n z :=
      ae_mono (Measure.restrict_le_self (s := S)) (hf n).coeFn_toLp
    have g : ∀ᵐ z ∂((ν).restrict S), (hg n).toLp (G n) z = G n z :=
      ae_mono (Measure.restrict_le_self (s := S)) (hg n).coeFn_toLp
    rw [integral_congr_ae (f.mono fun _ h ↦ congrArg (· ^ (2:ℕ)) h),
      integral_congr_ae (g.mono fun _ h ↦ congrArg (· ^ (2:ℕ)) h)]
    exact (vertical_trace_smooth_product hT hB (hf n) (hg n) (h n).1 (smooth n) (dF n)).2
  have f := ((vectorLpCut_continuous hS).continuousAt.tendsto.comp fL).norm.pow 2
  have g := ((vectorLpCut_continuous hS).continuousAt.tendsto.comp gL).norm.pow 2
  have R := ((tendsto_const_nhds (x := 2/T)).mul f).add
    ((tendsto_const_nhds (x := 2*T)).mul g)
  have L := le_of_tendsto_of_tendsto (aL.norm.pow 2) R (Eventually.of_forall P)
  simpa only [w_vertical_cut_norm_sq] using L

#print axioms vertical_trace_smooth_product
#print axioms vertical_trace_smooth_distance
#print axioms vertical_trace_exists_L2_limit
#print axioms vertical_trace_L2_limit_bound
end
end WassersteinHarmonicMapUniqueness
