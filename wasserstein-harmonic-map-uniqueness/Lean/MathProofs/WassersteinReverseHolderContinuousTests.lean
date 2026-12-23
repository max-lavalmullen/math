import MathProofs.WassersteinReverseHolderTestCriterion
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Transfer from signed bounded continuous tests to strong L².
Approximation in L²(μ+σ) ensures that the tested integral and the
surface norm both converge; approximating in L²(σ) alone would silently
assume away a possible singular component of μ. -/
open MeasureTheory MeasureTheory.Measure Set Filter InnerProductSpace BoundedContinuousFunction
open scoped ENNReal Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {Y : Type*} [MeasurableSpace Y] [MetricSpace Y] [BorelSpace Y]

set_option maxHeartbeats 2600000 in
theorem finiteMeasure_L2_density_of_continuous_tests {μ σ : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure σ] [(μ + σ).WeaklyRegular]
    {A : ℝ} (A0 : 0 ≤ A)
    (T : ∀ f : BoundedContinuousFunction Y ℝ, (∫ x, f x ∂μ) ≤ A*Real.sqrt (∫ x, (f x)^2 ∂σ)) :
    μ ≪ σ ∧ ∃ hk : MemLp (fun x ↦ (μ.rnDeriv σ x).toReal) 2 σ,
      (∫ x, ((μ.rnDeriv σ x).toReal)^2 ∂σ) ≤ A^2 := by
  apply finiteMeasure_L2_density_of_positive_tests A0
  intro f fm f0 hM
  obtain ⟨M,hM⟩ := hM
  let C := Real.sqrt (μ.real Set.univ)
  have C0 : 0 ≤ C := Real.sqrt_nonneg _
  have F : MemLp f 2 (μ+σ) := MemLp.of_bound fm.aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by simpa only [Real.norm_of_nonneg (f0 x)] using hM x)
  have m : μ ≤ μ + σ := Measure.le_add_right le_rfl
  have s : σ ≤ μ + σ := Measure.le_add_left le_rfl
  have Fμ := F.mono_measure m
  have Fσ := F.mono_measure s
  have eq {ν : Measure Y} {g : Y → ℝ} (G : MemLp g 2 ν) :
      Real.sqrt (∫ x, g x ^ 2 ∂ν) = ‖G.toLp g‖ := by
    rw [← real_L2_norm_sq_eq_integral_memLp G,Real.sqrt_sq (norm_nonneg _)]
  rw [eq Fσ]
  apply le_of_forall_pos_le_add
  intro ε ε0
  let δ := ε / (C+A+1)
  have pos : 0 < C+A+1 := by positivity
  have δ0 : 0 < δ := div_pos ε0 pos
  obtain ⟨g,gd,G⟩ := F.exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_pos.mpr δ0).ne'
  change eLpNorm (f - (g : Y → ℝ)) 2 (μ+σ) ≤ ENNReal.ofReal δ at gd
  have Gμ := G.mono_measure m
  have Gσ := G.mono_measure s
  have approx {ν : Measure Y} (hν : ν ≤ μ+σ) :
      ‖((F.sub G).mono_measure hν).toLp (f - (g : Y → ℝ))‖ ≤ δ := by
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne
      ((eLpNorm_mono_measure (f-(g:Y→ℝ)) hν).trans gd)).trans_eq
      (ENNReal.toReal_ofReal δ0.le)
  have intbound : (∫ x, f x ∂μ) ≤ (∫ x, g x ∂μ) + C*δ := by
    let h := Fμ.sub Gμ
    have oneP : MemLp (fun _ : Y ↦ (1:ℝ)) 2 μ := memLp_const _
    let v := oneP.toLp (fun _ : Y ↦ (1:ℝ))
    let w := h.toLp (f-(g:Y→ℝ))
    have vi : ‖v‖ = C := by
      change ‖oneP.toLp (fun _ : Y ↦ (1:ℝ))‖ = _
      rw [← eq oneP]
      simp [C,measureReal_def]
    have wi : inner ℝ v w = ∫ x, (f-(g:Y→ℝ)) x ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [oneP.coeFn_toLp,h.coeFn_toLp] with x a b
      change inner ℝ (v x) (w x) = _
      change v x = 1 at a
      change w x = _ at b
      simp [a,b,RCLike.inner_apply]
    have I := real_inner_le_norm v w
    rw [vi,wi] at I
    have e : ‖w‖ ≤ δ := approx m
    have H := I.trans (mul_le_mul_of_nonneg_left e C0)
    have iF : Integrable f μ := Fμ.integrable (by norm_num)
    have iG : Integrable (g : Y → ℝ) μ := Gμ.integrable (by norm_num)
    rw [integral_sub' iF iG] at H
    linarith only [H]
  have normbound : ‖Gσ.toLp (g:Y→ℝ)‖ ≤ ‖Fσ.toLp f‖ + δ := by
    have hb := approx s
    change ‖(Fσ.sub Gσ).toLp (f-(g:Y→ℝ))‖ ≤ δ at hb
    rw [MemLp.toLp_sub] at hb
    let F₂ : Lp ℝ 2 σ := Fσ.toLp f
    let G₂ : Lp ℝ 2 σ := Gσ.toLp (g:Y→ℝ)
    change ‖G₂‖ ≤ ‖F₂‖ + δ
    change ‖F₂-G₂‖ ≤ δ at hb
    calc
      ‖G₂‖ ≤ ‖F₂‖ + ‖F₂-G₂‖ := norm_le_insert F₂ G₂
      _ ≤ ‖F₂‖ + δ := add_le_add_left hb _
  have bound : (∫ x, g x ∂μ) ≤ A*‖Gσ.toLp (g:Y→ℝ)‖ := by
    rw [← eq Gσ]
    exact T g
  have B := intbound.trans (add_le_add_right (bound.trans
    (mul_le_mul_of_nonneg_left normbound A0)) _)
  have prod : (C+A+1)*δ = ε := by dsimp [δ]; field_simp
  linarith only [B,prod,δ0]
#print axioms finiteMeasure_L2_density_of_continuous_tests
end
end WassersteinHarmonicMapUniqueness
