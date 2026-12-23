import MathProofs.WassersteinStraightSegment
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A chord of length at most t can leave the domain only from the
t-collar. The original kinetic mass of those shrinking collars vanishes. -/
open MeasureTheory Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def chordCollar (Ω : Set E) (t : ℝ) : Set E :=
  Ω ∩ {x | ¬∀ w ∈ Metric.closedBall 0 t, x+w ∈ Ω}

theorem bad_straight_chord_mem_collar {Ω : Set E} {x z : E} {t : ℝ}
    (t0 : 0 ≤ t) (nz : ‖z‖ ≤ 1) (hx : x ∈ Ω)
    (bad : ¬straightInterior Ω x (t • z)) : x ∈ chordCollar Ω t := by
  refine ⟨hx,fun h ↦ bad ?_⟩
  intro u hu
  apply h
  rw [Metric.mem_closedBall,dist_zero_right,smul_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hu.1 t0)]
  calc
    u*t*‖z‖ ≤ u*t*1 := mul_le_mul_of_nonneg_left nz (mul_nonneg hu.1 t0)
    _ ≤ t := by simpa only [mul_one,one_mul] using mul_le_mul_of_nonneg_right hu.2 t0

theorem chordCollar_measurable [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (oΩ : IsOpen Ω) (t : ℝ) : MeasurableSet (chordCollar Ω t) := by
  have op : IsOpen {x : E | ∀ w ∈ Metric.closedBall 0 t, x+w ∈ Ω} := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact (isCompact_closedBall (0:E) t).eventually_forall_of_forall_eventually
      (fun w hw ↦ (continuous_fst.add continuous_snd).continuousAt (oΩ.mem_nhds (hx w hw)))
  exact oΩ.measurableSet.inter op.measurableSet.compl

theorem chordCollar_eventually_avoids_point {Ω : Set E} (oΩ : IsOpen Ω) (x : E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x ∉ chordCollar Ω t := by
  by_cases hx : x ∈ Ω
  · obtain ⟨r,r0,hr⟩ := Metric.isOpen_iff.mp oΩ x hx
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds r0)] with t ht
    rintro ⟨_,hb⟩
    apply hb
    intro w hw
    apply hr
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact (by simpa only [Metric.mem_closedBall,dist_zero_right] using hw : ‖w‖ ≤ t).trans_lt ht
  · exact Eventually.of_forall (fun t h ↦ hx h.1)

theorem shrinking_chord_collar_integral [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) {f : Z → ℝ} (hf : Integrable f ρ)
    {F : Z → E} (mF : Measurable F) {Ω : Set E} (oΩ : IsOpen Ω) :
    Tendsto (fun t : ℝ ↦ ∫ p in F ⁻¹' chordCollar Ω t, f p ∂ρ) (𝓝[>] 0) (𝓝 0) := by
  have m (t : ℝ) : MeasurableSet (F ⁻¹' chordCollar Ω t) :=
    (chordCollar_measurable oΩ t).preimage mF
  simp_rw [← integral_indicator (m _)]
  have J : Tendsto (fun t : ℝ ↦ ∫ p, (F ⁻¹' chordCollar Ω t).indicator f p ∂ρ)
      (𝓝[>] 0) (𝓝 (∫ _ : Z, (0:ℝ) ∂ρ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖f p‖)
    · exact Eventually.of_forall (fun t ↦ (hf.indicator (m t)).aestronglyMeasurable)
    · exact Eventually.of_forall (fun t ↦ ae_of_all _ fun p ↦ by
        by_cases hp : F p ∈ chordCollar Ω t <;> simp [hp])
    · exact hf.norm
    · refine ae_of_all _ fun p ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [chordCollar_eventually_avoids_point oΩ (F p)] with t ht
      have h : p ∉ F ⁻¹' chordCollar Ω t := ht
      exact (indicator_of_notMem h f).symm
  simpa only [integral_zero] using J

theorem chordCollar_translate {Ω : Set E} {t r : ℝ} {x y : E}
    (hx : x ∈ chordCollar Ω t) (hy : y ∈ Ω) (hn : ‖y-x‖ ≤ r) :
    y ∈ chordCollar Ω (t+r) := by
  classical
  have hbad : ¬∀ w : E, w ∈ Metric.closedBall 0 t → x+w ∈ Ω := hx.2
  obtain ⟨w,h⟩ := not_forall.mp hbad
  have hw : w ∈ Metric.closedBall 0 t := by
    by_contra hm
    exact h (fun hh ↦ False.elim (hm hh))
  have hnw : x+w ∉ Ω := fun q ↦ h (fun _ ↦ q)
  have hnorm : ‖w‖ ≤ t := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
  refine ⟨hy,fun H ↦ hnw ?_⟩
  have B : x+w-y ∈ Metric.closedBall 0 (t+r) := by
    rw [Metric.mem_closedBall,dist_zero_right,show x+w-y = w-(y-x) by abel]
    exact (norm_sub_le _ _).trans (add_le_add hnorm hn)
  have eq : y+(x+w-y)=x+w := by abel
  simpa only [eq] using H _ B

#print axioms bad_straight_chord_mem_collar
#print axioms chordCollar_measurable
#print axioms shrinking_chord_collar_integral
#print axioms chordCollar_translate
end
end WassersteinHarmonicMapUniqueness
