import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! One-sided truncated interior integrals converge without any
hypothesis on the integrand at the boundary. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

theorem positive_truncation_integral_tendsto {h f : Z → ℝ} (hm : Measurable h)
    (fi : IntegrableOn f {z | 0 < h z} μ) :
    Tendsto (fun t : ℝ => ∫ x in {z | t < h z}, f x ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in {z | 0 < h z}, f x ∂μ)) := by
  let S : Set Z := {z | 0 < h z}
  let ρ := μ.restrict S
  let V (t : ℝ) : Set Z := {z | t < h z}
  have Vm (t : ℝ) : MeasurableSet (V t) := measurableSet_lt measurable_const hm
  have Sm : MeasurableSet S := Vm 0
  have Fint : Integrable f ρ := fi
  let G (t : ℝ) := (V t).indicator f
  have trg : Tendsto (fun t => ∫ x, G t x ∂ρ) (𝓝[>] (0:ℝ)) (𝓝 (∫ x, f x ∂ρ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    · exact Eventually.of_forall fun t => Fint.aestronglyMeasurable.indicator (Vm t)
    · exact Eventually.of_forall fun t => Eventually.of_forall fun x => by
        by_cases hx : x ∈ V t
        · simp [G,hx]
        · simp [G,hx]
    · exact Fint.norm
    · filter_upwards [ae_restrict_mem Sm] with x hx
      have hx0 : 0 < h x := hx
      have H : ∀ᶠ t : ℝ in 𝓝 0, t < h x := Iio_mem_nhds hx0
      have L := H.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      exact tendsto_const_nhds.congr' (L.mono fun t ht =>
        (indicator_of_mem (show x ∈ V t from ht) f).symm)
  have e : (fun t => ∫ x, G t x ∂ρ) =ᶠ[𝓝[>] 0] (fun t : ℝ => ∫ x in V t, f x ∂μ) := by
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    filter_upwards [ht] with t h
    have H : V t ⊆ S := fun x hx => h.trans hx
    change (∫ x, (V t).indicator f x ∂ρ) = _
    rw [integral_indicator (Vm t)]
    change (∫ x, f x ∂((μ.restrict S).restrict (V t))) = _
    rw [Measure.restrict_restrict (Vm t),Set.inter_eq_left.mpr H]
  exact trg.congr' e

#print axioms positive_truncation_integral_tendsto
end
end WassersteinHarmonicMapUniqueness
