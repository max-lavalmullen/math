import MathProofs.WassersteinBoundedMultiplierLimit

/-! The gradient-factor estimate for smooth truncations, now with a
converging gradient field as well as a converging scalar input. -/
open MeasureTheory Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def boundedMultiplier_memLp {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ}
    (bφ : ∀ t, ‖φ t‖ ≤ C) (a : Lp ℝ 2 μ) (G : Lp H 2 μ) :
    MemLp (fun x ↦ φ (a x) • G x) 2 μ :=
  (Lp.memLp G).of_le_mul (c := C)
    (((hφ.comp_stronglyMeasurable (Lp.stronglyMeasurable a)).smul
      (Lp.stronglyMeasurable G)).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by rw [norm_smul]; gcongr; exact bφ _)

def boundedMultiplier {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ}
    (bφ : ∀ t, ‖φ t‖ ≤ C) (a : Lp ℝ 2 μ) (G : Lp H 2 μ) : Lp H 2 μ :=
  (boundedMultiplier_memLp hφ bφ a G).toLp (fun x ↦ φ (a x) • G x)

theorem boundedMultiplier_norm {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ}
    (bφ : ∀ t, ‖φ t‖ ≤ C) (a : Lp ℝ 2 μ) (G : Lp H 2 μ) :
    ‖boundedMultiplier hφ bφ a G‖ ≤ C * ‖G‖ := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (bφ 0)
  unfold boundedMultiplier
  rw [Lp.norm_toLp,Lp.norm_def, ← ENNReal.toReal_ofReal C0, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top G))
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (Eventually.of_forall fun x ↦ by rw [norm_smul]; gcongr; exact bφ _) 2

theorem boundedMultiplier_joint_tendsto {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ}
    (bφ : ∀ t, ‖φ t‖ ≤ C) {a : ℕ → Lp ℝ 2 μ} {b : Lp ℝ 2 μ}
    (lim : Tendsto a atTop (𝓝 b)) {G : ℕ → Lp H 2 μ} {F : Lp H 2 μ}
    (gLim : Tendsto G atTop (𝓝 F)) :
    Tendsto (fun n ↦ boundedMultiplier hφ bφ (a n) (G n)) atTop
      (𝓝 (boundedMultiplier hφ bφ b F)) := by
  let B (n : ℕ) := (boundedWeightedDifference hφ bφ (a n) b F).toLp _
  have B0 : Tendsto B atTop (𝓝 0) := bounded_weighted_difference_tendsto hφ bφ lim F
  have eq (n : ℕ) : boundedMultiplier hφ bφ (a n) (G n) - boundedMultiplier hφ bφ b F =
      boundedMultiplier hφ bφ (a n) (G n-F) + B n := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (boundedMultiplier hφ bφ (a n) (G n))
        (boundedMultiplier hφ bφ b F),
      Lp.coeFn_add (boundedMultiplier hφ bφ (a n) (G n-F)) (B n),
      (boundedMultiplier_memLp hφ bφ (a n) (G n)).coeFn_toLp,
      (boundedMultiplier_memLp hφ bφ b F).coeFn_toLp,
      (boundedMultiplier_memLp hφ bφ (a n) (G n-F)).coeFn_toLp,
      (boundedWeightedDifference hφ bφ (a n) b F).coeFn_toLp,
      Lp.coeFn_sub (G n) F] with x h1 h2 h3 h4 h5 h6 h7
    change _ = boundedMultiplier hφ bφ (a n) (G n) x - boundedMultiplier hφ bφ b F x at h1
    change _ = boundedMultiplier hφ bφ (a n) (G n-F) x + B n x at h2
    change boundedMultiplier hφ bφ (a n) (G n) x = _ at h3
    change boundedMultiplier hφ bφ b F x = _ at h4
    change boundedMultiplier hφ bφ (a n) (G n-F) x = _ at h5
    change B n x = _ at h6
    rw [h1,h2,h3,h4,h5,h6]
    change (G n-F) x = G n x-F x at h7
    rw [h7,smul_sub,sub_smul]
    abel
  have g0 : Tendsto (fun n ↦ ‖G n-F‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp gLim
  have b0 : Tendsto (fun n ↦ ‖B n‖) atTop (𝓝 0) := by
    simpa only [dist_zero_right] using tendsto_iff_dist_tendsto_zero.mp B0
  have U : Tendsto (fun n ↦ C*‖G n-F‖+‖B n‖) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using ((tendsto_const_nhds (x := C)).mul g0).add b0
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds U (fun _ ↦ dist_nonneg) ?_
  intro n
  change dist (boundedMultiplier hφ bφ (a n) (G n)) (boundedMultiplier hφ bφ b F) ≤ _
  rw [dist_eq_norm,eq n]
  exact (norm_add_le _ _).trans (add_le_add_right (boundedMultiplier_norm hφ bφ _ _) _)

#print axioms boundedMultiplier_norm
#print axioms boundedMultiplier_joint_tendsto
end
end WassersteinHarmonicMapUniqueness
