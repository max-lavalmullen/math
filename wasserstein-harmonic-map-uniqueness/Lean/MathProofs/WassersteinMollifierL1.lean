import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strong L¹ approximation by the actual normed shrinking smooth bump.
Use preservation of mass and convergence of the overlap, not a false
pointwise domination by the limiting integrable function. -/
open ContinuousLinearMap Set Filter MeasureTheory
open scoped Convolution Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

abbrev mollReal (μ : Measure E) (p : ContDiffBump (0:E)) (g : E → ℝ) : E → ℝ :=
  p.normed μ ⋆[lsmul ℝ ℝ, μ] g

theorem mollReal_integrable (p : ContDiffBump (0:E)) {g : E → ℝ} (hg : Integrable g μ) :
    Integrable (mollReal μ p g) μ :=
  (p.continuous_normed.integrable_of_hasCompactSupport p.hasCompactSupport_normed).integrable_convolution (lsmul ℝ ℝ) hg

theorem mollReal_mass (p : ContDiffBump (0:E)) {g : E → ℝ} (hg : Integrable g μ) :
    (∫ x, mollReal μ p g x ∂μ) = ∫ x, g x ∂μ := by
  rw [mollReal,integral_convolution _
    (p.continuous_normed.integrable_of_hasCompactSupport p.hasCompactSupport_normed) hg,
    p.integral_normed,lsmul_apply,one_smul]

theorem mollReal_nonneg (p : ContDiffBump (0:E)) {g : E → ℝ} (hg : 0 ≤ᵐ[μ] g) (x : E) :
    0 ≤ mollReal μ p g x := by
  change 0 ≤ ∫ y, p.normed μ y * g (x-y) ∂μ
  have he := (quasiMeasurePreserving_sub_left_of_right_invariant μ x).ae hg
  exact integral_nonneg_of_ae (he.mono fun y hy ↦ mul_nonneg (p.nonneg_normed y) hy)

theorem mollReal_L1_nonneg {φ : ℕ → ContDiffBump (0:E)}
    (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0))
    (h'φ : ∃ A : ℝ, ∀ᶠ n in atTop, (φ n).rOut ≤ A*(φ n).rIn)
    {g : E → ℝ} (hg : Integrable g μ) (g0 : 0 ≤ᵐ[μ] g) :
    Tendsto (fun n ↦ ∫ x, |mollReal μ (φ n) g x - g x| ∂μ) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := h'φ
  let F (n : ℕ) := mollReal μ (φ n) g
  have hF (n : ℕ) : Integrable (F n) μ := mollReal_integrable (φ n) hg
  have pF (n : ℕ) (x : E) : 0 ≤ F n x := mollReal_nonneg (φ n) g0 x
  have Tend : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (g x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ hA hg.locallyIntegrable
  let M (n : ℕ) (x : E) := min (F n x) (g x)
  have mM (n : ℕ) : AEStronglyMeasurable (M n) μ :=
    (hF n).aestronglyMeasurable.inf hg.aestronglyMeasurable
  have leM (n : ℕ) : ∀ᵐ x ∂μ, ‖M n x‖ ≤ g x := by
    filter_upwards [g0] with x hx
    change ‖min (F n x) (g x)‖ ≤ g x
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (pF n x) hx)]
    exact min_le_right _ _
  have iM (n : ℕ) : Integrable (M n) μ := hg.mono' (mM n) (leM n)
  have TM : Tendsto (fun n ↦ ∫ x, M n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence g mM hg leM
    filter_upwards [Tend] with x hx
    simpa only [M,min_self] using hx.min (tendsto_const_nhds (x := g x))
  have I := ((tendsto_const_nhds (x := (∫ x, g x ∂μ) + (∫ x, g x ∂μ)) (f := atTop)).sub
    ((tendsto_const_nhds (x := (2:ℝ))).mul TM))
  have hz : ((∫ x, g x ∂μ) + (∫ x, g x ∂μ)) - 2*(∫ x, g x ∂μ) = 0 := by ring
  rw [hz] at I
  refine I.congr (fun n ↦ ?_)
  have ee (x : E) : |F n x-g x| = F n x+g x-2*M n x := by
    dsimp only [M]
    rcases le_total (F n x) (g x) with H|H
    · rw [abs_of_nonpos (sub_nonpos.mpr H),min_eq_left H]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr H),min_eq_right H]; ring
  change ((∫ x, g x ∂μ)+(∫ x, g x ∂μ))-2*(∫ x, M n x ∂μ) =
    ∫ x, |F n x-g x| ∂μ
  simp_rw [ee]
  have ES : (∫ x, F n x+g x-2*M n x ∂μ) =
      (∫ x, F n x ∂μ) + (∫ x, g x ∂μ) - 2*(∫ x, M n x ∂μ) := by
    calc
      _ = (∫ x, F n x+g x ∂μ) - (∫ x, 2*M n x ∂μ) :=
        integral_sub ((hF n).add hg) ((iM n).const_mul 2)
      _ = _ := by rw [show (∫ x, F n x+g x ∂μ) = (∫ x, F n x ∂μ)+(∫ x, g x ∂μ)
        from integral_add (hF n) hg,integral_const_mul]
  rw [ES, show (∫ x, F n x ∂μ) = ∫ x, g x ∂μ by exact mollReal_mass (φ n) hg]

theorem mollReal_sub (p : ContDiffBump (0:E)) {g h : E → ℝ}
    (hg : LocallyIntegrable g μ) (hh : LocallyIntegrable h μ) (x : E) :
    mollReal μ p (fun y ↦ g y-h y) x =
      mollReal μ p g x-mollReal μ p h x := by
  let m := p.normed μ
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have Ig : Integrable (fun y ↦ m y * g (x-y)) μ :=
    p.hasCompactSupport_normed.convolutionExists_left L p.continuous_normed hg x
  have Ih : Integrable (fun y ↦ m y * h (x-y)) μ :=
    p.hasCompactSupport_normed.convolutionExists_left L p.continuous_normed hh x
  change (∫ y, m y * (g (x-y)-h (x-y)) ∂μ) =
    (∫ y, m y*g (x-y) ∂μ)-(∫ y, m y*h (x-y) ∂μ)
  simp only [mul_sub, integral_sub Ig Ih]

theorem mollReal_L1 {φ : ℕ → ContDiffBump (0:E)}
    (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0))
    (h'φ : ∃ A : ℝ, ∀ᶠ n in atTop, (φ n).rOut ≤ A*(φ n).rIn)
    {g : E → ℝ} (hg : Integrable g μ) :
    Tendsto (fun n ↦ ∫ x, |mollReal μ (φ n) g x - g x| ∂μ) atTop (𝓝 0) := by
  let G (x : E) := max (g x) 0
  let H (x : E) := max (-g x) 0
  have Ig : Integrable G μ := hg.sup (integrable_zero _ _ _)
  have Ih : Integrable H μ := hg.neg.sup (integrable_zero _ _ _)
  have pG : 0 ≤ᵐ[μ] G := Eventually.of_forall fun _ ↦ le_max_right _ _
  have pH : 0 ≤ᵐ[μ] H := Eventually.of_forall fun _ ↦ le_max_right _ _
  have e : (fun x ↦ G x-H x) = g := by
    funext x
    dsimp only [G,H]
    rcases le_total (g x) 0 with j|j
    · rw [max_eq_right j,max_eq_left (by linarith : 0 ≤ -g x)]
      ring
    · rw [max_eq_left j,max_eq_right (by linarith : -g x ≤ 0),sub_zero]
  have J := (mollReal_L1_nonneg hφ h'φ Ig pG).add (mollReal_L1_nonneg hφ h'φ Ih pH)
  rw [zero_add] at J
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds J
  · exact fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _
  · intro n
    change (∫ x, |mollReal μ (φ n) g x-g x| ∂μ) ≤
      (∫ x, |mollReal μ (φ n) G x-G x| ∂μ)+(∫ x, |mollReal μ (φ n) H x-H x| ∂μ)
    have bG : Integrable (fun x ↦ |mollReal μ (φ n) G x-G x|) μ :=
      ((mollReal_integrable (φ n) Ig).sub Ig).abs
    have bH : Integrable (fun x ↦ |mollReal μ (φ n) H x-H x|) μ :=
      ((mollReal_integrable (φ n) Ih).sub Ih).abs
    rw [← integral_add bG bH]
    apply integral_mono ((mollReal_integrable (φ n) hg).sub hg).abs (bG.add bH)
    intro x
    have E := congrFun e x
    change G x-H x = g x at E
    have eq := mollReal_sub (φ n) Ig.locallyIntegrable Ih.locallyIntegrable x
    rw [e] at eq
    change |mollReal μ (φ n) g x-g x| ≤ |mollReal μ (φ n) G x-G x|+|mollReal μ (φ n) H x-H x|
    rw [eq,← E]
    have he : (mollReal μ (φ n) G x-mollReal μ (φ n) H x)-(G x-H x) =
        (mollReal μ (φ n) G x-G x)-(mollReal μ (φ n) H x-H x) := by ring
    rw [he]
    simpa only [sub_zero,zero_sub,abs_neg] using
      abs_sub_le (mollReal μ (φ n) G x-G x) 0 (mollReal μ (φ n) H x-H x)

#print axioms mollReal_L1
#print axioms mollReal_L1_nonneg
end
end WassersteinHarmonicMapUniqueness
