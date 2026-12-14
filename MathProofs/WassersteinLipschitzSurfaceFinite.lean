import MathProofs.WassersteinBilipScalarSurfaceTrace

/-! A finite atlas with bounded graph footprints gives finite
Hausdorff surface measure in the exact dimension of the source boundary. -/
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "Z" => (Fin d → ℝ)

theorem sourceSurface_finite_of_rigid_lipschitz {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (neqΩ : Ωᶜ.Nonempty)
    (ch : HasRigidLipschitzBoundaryCharts Ω) : IsFiniteMeasure (sourceSurface Ω) := by
  obtain ⟨p,s,_,_,_,pr,out,cv,_⟩ := finite_rigid_bilip_collar_cover oΩ bΩ neqΩ ch
  refine ⟨?_⟩
  rw [sourceSurface,Measure.restrict_apply_univ]
  refine ((measure_mono cv).trans (measure_biUnion_finset_le s (fun j ↦ (p j).patch))).trans_lt
    (ENNReal.sum_lt_top.mpr (fun j _ ↦ ?_))
  have hb := bilip_two_sided_plaque_base_bounded bΩ (p j) (pr j) (out j)
  have dim : (Module.finrank ℝ Z : ℝ) = d := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have fin : (μH[(d:ℝ)] : Measure Z) (p j).B < ⊤ := by
    rw [← dim]
    exact hb.measure_lt_top
  have L := (p j).lip.hausdorffMeasure_image_le (show 0 ≤ (d:ℝ) by positivity) (p j).B
  exact L.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top) fin)

#print axioms sourceSurface_finite_of_rigid_lipschitz
end
end WassersteinHarmonicMapUniqueness
