import MathProofs.WassersteinWeakScalarChain
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The actual scalar entropy t log t obeys the weak directional chain
rule on any positive bounded density slice. -/
open ContinuousLinearMap Set Filter MeasureTheory Metric
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem exists_smooth_entropy_extension {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
      ∀ t ∈ Icc a b, F t = t * Real.log t ∧ deriv F t = 1 + Real.log t := by
  let c := (a+b)/2
  let r := (b-a)/2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  let p : ContDiffBump c := ⟨r+a/3,r+2*a/3,by linarith,by linarith⟩
  let F (t : ℝ) := p t * (t*Real.log t)
  have hp0 : (0:ℝ) ∉ tsupport (p : ℝ → ℝ) := by
    rw [p.tsupport_eq]
    intro j
    rw [Metric.mem_closedBall,Real.dist_eq,zero_sub,abs_neg,abs_of_pos hc] at j
    change c ≤ r+2*a/3 at j
    dsimp [c,r] at j
    linarith
  have hzero : ∀ᶠ t in 𝓝 (0:ℝ), F t = 0 := by
    filter_upwards [(isClosed_tsupport (p:ℝ→ℝ)).isOpen_compl.mem_nhds hp0] with t ht
    change t ∉ tsupport (p : ℝ → ℝ) at ht
    simp [F,image_eq_zero_of_notMem_tsupport ht]
  refine ⟨F,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro t
    by_cases h : t = 0
    · subst t
      exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq hzero
    · exact p.contDiff.contDiffAt.mul (contDiffAt_id.mul (Real.contDiffAt_log.mpr h))
  intro t ht
  have tp : 0 < t := ha.trans_le ht.1
  have ht' : t ∈ ball c p.rIn := by
    rw [Metric.mem_ball,Real.dist_eq]
    change |t-c| < r+a/3
    rw [abs_lt]
    dsimp [c,r]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have P : ∀ᶠ y in 𝓝 t, p y = 1 := p.eventuallyEq_one_of_mem_ball ht'
  have EF : F =ᶠ[𝓝 t] fun y ↦ y*Real.log y :=
    P.mono fun y hy ↦ by simp [F,hy]
  refine ⟨EF.eq_of_nhds,?_⟩
  have D := (hasDerivAt_id t).mul (Real.hasDerivAt_log tp.ne')
  have D' := D.congr_of_eventuallyEq EF
  rw [D'.deriv]
  field_simp [tp.ne']
  ring

theorem weakDirectionalDerivative_entropy_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) (e : E) {g g' : E → ℝ}
    (ig : LocallyIntegrable g μ) (ig' : Integrable g' μ)
    (wg : weakDirectionalDerivative μ U e g g') {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : ∀ᵐ x ∂μ, g x ∈ Icc a b) :
    weakDirectionalDerivative μ U e (fun x ↦ g x*Real.log (g x))
      (fun x ↦ (1+Real.log (g x))*g' x) := by
  obtain ⟨F,hF,HF⟩ := exists_smooth_entropy_extension ha hab
  have W := weakDirectionalDerivative_chain_Icc hU e ig ig' wg hb (hF.of_le (by simp))
  intro ψ hψ hψC hψS
  rw [← integral_congr_ae (hb.mono fun x hx ↦ congrArg (fun z ↦ z * fderiv ℝ ψ x e) (HF _ hx).1),
    ← integral_congr_ae (hb.mono fun x hx ↦ congrArg (fun z ↦ (z*g' x)*ψ x) (HF _ hx).2)]
  exact W ψ hψ hψC hψS

#print axioms weakDirectionalDerivative_entropy_Icc
end
end WassersteinHarmonicMapUniqueness
