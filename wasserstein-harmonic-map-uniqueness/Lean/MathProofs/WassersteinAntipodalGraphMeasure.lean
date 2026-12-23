import MathProofs.WassersteinAntipodalKernel

/-! The joint law of a deterministic trajectory is the literal graph
pushforward, including for restricted source volume. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem compProd_diracGraph {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure X) [SFinite μ] {a : X → Y} (ma : Measurable a) :
    μ.compProd (Kernel.deterministic a ma) = μ.map (fun x ↦ (x,a x)) := by
  ext S hS
  have mg : Measurable (fun x : X ↦ (x,a x)) := measurable_id.prodMk ma
  rw [Measure.compProd_apply hS,Measure.map_apply mg hS]
  have H (x : X) : Kernel.deterministic a ma x (Prod.mk x ⁻¹' S) =
      ((fun x : X ↦ (x,a x)) ⁻¹' S).indicator (fun _ ↦ (1:ℝ≥0∞)) x := by
    rw [Kernel.deterministic_apply,Measure.dirac_apply']
    · rfl
    · exact hS.preimage (measurable_const.prodMk measurable_id)
  simp_rw [H]
  rw [lintegral_indicator (hS.preimage mg),setLIntegral_one]

theorem antipodal_phase_two_graphs {d q : ℕ} (Ω : Set (Coord d)) (a : Coord d → Coord q) (ma : Measurable a) :
    phaseMeasure Ω (antipodalKernel a ma) =
      (1/2 : ℝ≥0∞) • ((volume.restrict Ω).map (fun x ↦ (x,a x))) +
      (1/2 : ℝ≥0∞) • ((volume.restrict Ω).map (fun x ↦ (x,-a x))) := by
  rw [antipodalKernel,phaseMeasure_equalKernel]
  simp only [equalMixture,halfLaw,phaseMeasure,compProd_diracGraph]

#print axioms compProd_diracGraph
#print axioms antipodal_phase_two_graphs
end
end WassersteinHarmonicMapUniqueness
