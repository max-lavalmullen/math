import MathProofs.WassersteinInteriorWeakGraph
import MathProofs.WassersteinWeakGraphCutoff

/-! The actual zero-Dirichlet graph follows from interior cutoffs
whose derivative error tends to zero in L². -/
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem weak_dirichlet_graph_of_cutoffs {Ω : Set E} (oΩ : IsOpen Ω)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mG : MemLp G 2 ℒ)
    (outside : ∀ᵐ x ∂ℒ, x ∉ Ω → f x = 0 ∧ G x = 0)
    (weak : ∀ z : E, weakDirectionalDerivative ℒ Ω z f (directionGrad G z))
    (χ : ℕ → E → ℝ) (sm : ∀ n, ContDiff ℝ ∞ (χ n)) (cp : ∀ n, HasCompactSupport (χ n))
    (sp : ∀ n, tsupport (χ n) ⊆ Ω) (rng : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (lim : ∀ x ∈ Ω, Tendsto (fun n ↦ χ n x) atTop (𝓝 1))
    (mErr : ∀ n, MemLp (fun x ↦ f x • gradient (χ n) x) 2 ℒ)
    (err : Tendsto (fun n ↦ ∫ x, ‖f x • gradient (χ n) x‖^2 ∂ℒ) atTop (𝓝 0)) :
    (mf.toLp f,mG.toLp G) ∈ zeroDirichletGraph Ω := by
  classical
  let m (n : ℕ) : AEStronglyMeasurable (χ n) ℒ := (sm n).continuous.aestronglyMeasurable
  let z (n : ℕ) : ∀ᵐ x ∂ℒ, ‖χ n x‖ ≤ 1 := Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (rng n x).1]; exact (rng n x).2
  let af (n : ℕ) := w_l2_smul_mem (m n) mf (z n)
  let aG (n : ℕ) := w_l2_smul_mem (m n) mG (z n)
  let a (n : ℕ) :=
    ((af n).toLp (fun x ↦ χ n x • f x),
      (aG n).toLp (fun x ↦ χ n x • G x) + (mErr n).toLp (fun x ↦ f x • gradient (χ n) x))
  have ha (n : ℕ) : a n ∈ zeroDirichletGraph Ω := by
    have hs : tsupport (fun x ↦ χ n x * f x) ⊆ Ω := tsupport_mul_subset_left.trans (sp n)
    have H := dirichlet_graph_mem_of_compact_interior_weak oΩ (af n) ((aG n).add (mErr n))
      ((cp n).mul_right) hs
      (globalWeakGradient_smooth_cutoff mf mG weak (sm n) (cp n) (sp n))
    change ((af n).toLp _,(aG n).toLp _+(mErr n).toLp _) ∈ _
    rw [← MemLp.toLp_add]
    exact H
  let c (n : ℕ) (x : E) := if x ∈ Ω then χ n x else 1
  have cm (n : ℕ) : AEStronglyMeasurable (c n) ℒ :=
    (Measurable.ite oΩ.measurableSet (sm n).continuous.measurable measurable_const).aestronglyMeasurable
  have cr (n : ℕ) : ∀ᵐ x ∂ℒ, 0 ≤ c n x ∧ c n x ≤ 1 := Eventually.of_forall fun x ↦ by
    by_cases h : x ∈ Ω
    · simpa [c,h] using rng n x
    · simp [c,h]
  have cl : ∀ᵐ x ∂ℒ, Tendsto (fun n ↦ c n x) atTop (𝓝 1) := Eventually.of_forall fun x ↦ by
    by_cases h : x ∈ Ω
    · simpa [c,h] using lim x h
    · simp [c,h]
  have fl : Tendsto (fun n ↦ (af n).toLp (fun x ↦ χ n x • f x)) atTop (𝓝 (mf.toLp f)) := by
    apply (w_l2_multiplier_tendsto_one cm mf cr cl).congr
    intro n
    apply MemLp.toLp_congr
    filter_upwards [outside] with x h
    by_cases hx : x ∈ Ω
    · simp [c,hx]
    · simp [(h hx).1]
  have gL : Tendsto (fun n ↦ (aG n).toLp (fun x ↦ χ n x • G x)) atTop (𝓝 (mG.toLp G)) := by
    apply (w_l2_multiplier_tendsto_one cm mG cr cl).congr
    intro n
    apply MemLp.toLp_congr
    filter_upwards [outside] with x h
    by_cases hx : x ∈ Ω
    · simp [c,hx]
    · simp [(h hx).2]
  have dL : Tendsto (fun n ↦ (mErr n).toLp (fun x ↦ f x • gradient (χ n) x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have he := (Real.continuous_sqrt.tendsto (0:ℝ)).comp err
    simp_rw [← w_l2_norm_sq (mErr _)] at he
    simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)] using he
  exact (zeroDirichletGraph_closed Ω).mem_of_tendsto
    (show Tendsto a atTop (𝓝 (mf.toLp f,mG.toLp G)) from
      by simpa only [add_zero] using fl.prodMk_nhds (gL.add dL)) (Eventually.of_forall ha)

#print axioms weak_dirichlet_graph_of_cutoffs
end
end WassersteinHarmonicMapUniqueness
