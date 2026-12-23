import MathProofs.WassersteinBoundedEVIShift

/-! Pointwise entropy limits for the two distinct parameters. This
uses monotonicity and lower semicontinuity, not entropy continuity
in the probability law at time zero. -/
open Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem positive_scaled_time_tendsto_right (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ a+c*t) (𝓝[>] 0) (𝓝[>] a) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Continuous (fun t : ℝ ↦ a+c*t) := continuous_const.add (continuous_const.mul continuous_id)
    simpa only [mul_zero,add_zero] using
      (h.continuousAt (x:=0)).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)] with t ht
    exact lt_add_of_pos_right a (mul_pos hc ht)

theorem entropy_two_parameter_pointwise_right_limit {Y : Type*} [PseudoMetricSpace Y]
    {S : ℝ → Y → Y} {Ent : Y → ℝ}
    (cs : ∀ x, Continuous (fun t ↦ S t x))
    (ls : LowerSemicontinuous Ent)
    (dec : ∀ x, AntitoneOn (fun t ↦ Ent (S t x)) (Ici 0))
    (x : Y) {a c : ℝ} (a0 : 0 ≤ a) (c0 : 0 ≤ c) :
    Tendsto (fun t ↦ Ent (S (a+c*t) x)) (𝓝[>] 0) (𝓝 (Ent (S a x))) := by
  by_cases hc : c = 0
  · simp [hc,tendsto_const_nhds]
  · exact (positive_time_continuousOn_energy_right ls dec le_rfl a0 (cs x).continuousOn).comp
      (positive_scaled_time_tendsto_right a (lt_of_le_of_ne c0 (Ne.symm hc)))

#print axioms positive_scaled_time_tendsto_right
#print axioms entropy_two_parameter_pointwise_right_limit
end
end WassersteinHarmonicMapUniqueness
