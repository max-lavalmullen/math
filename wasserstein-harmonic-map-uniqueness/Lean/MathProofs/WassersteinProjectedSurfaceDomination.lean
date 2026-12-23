import MathProofs.WassersteinGraphHausdorff

/-! The base Hausdorff measure pushed onto a graph is dominated by
the actual graph Hausdorff measure. This is the inequality needed
for L² estimates on a chart; it does not require an area formula
or convergence of Jacobians on smooth approximants. -/
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
  [BorelSpace X] [BorelSpace Y]

theorem hausdorff_map_restrict_le_of_lipschitz_left_inverse {s : Set X} {F : X → Y} {P : Y → X}
    (Fm : Measurable F) (P1 : LipschitzWith 1 P)
    (inv : ∀ x ∈ s, P (F x) = x) {a : ℝ} (a0 : 0 ≤ a) :
    (μH[a].restrict s).map F ≤ μH[a].restrict (F '' s) := by
  refine Measure.le_iff.mpr ?_
  intro J Jm
  rw [Measure.map_apply Fm Jm,Measure.restrict_apply (Fm Jm),Measure.restrict_apply Jm]
  let A := F ⁻¹' J ∩ s
  have h₁ : A ⊆ P '' (F '' A) := fun x xA ↦
    ⟨F x,mem_image_of_mem F xA,inv x xA.2⟩
  have h₂ : F '' A ⊆ J ∩ F '' s := by
    rintro y ⟨x,xA,rfl⟩
    exact ⟨xA.1,mem_image_of_mem F xA.2⟩
  have H := P1.hausdorffMeasure_image_le a0 (F '' A)
  -- The scale factor at Lipschitz constant 1 is exactly 1.
  simp only [NNReal.coe_one,ENNReal.coe_one,ENNReal.one_rpow,one_mul] at H
  exact (measure_mono h₁).trans (H.trans (measure_mono h₂))

theorem hausdorff_graph_projected_square_bound {Y₀ : Type*} [NormedAddCommGroup Y₀]
    [MeasurableSpace Y₀] [BorelSpace Y₀] {g : Y₀ → ℝ} (gC : Continuous g)
    {s : Set Y₀} {a : ℝ} (a0 : 0 ≤ a) {f : Y₀ × ℝ → ℝ}
    (fm : Measurable f) :
    (∫⁻ x in s, ENNReal.ofReal ((f (x,g x))^2) ∂μH[a]) ≤
      ∫⁻ y in (fun x : Y₀ ↦ (x,g x)) '' s, ENNReal.ofReal ((f y)^2) ∂μH[a] := by
  let F (x : Y₀) : Y₀ × ℝ := (x,g x)
  have Fm : Measurable F := (continuous_id.prodMk gC).measurable
  have h := hausdorff_map_restrict_le_of_lipschitz_left_inverse Fm
    (LipschitzWith.prod_fst : LipschitzWith 1 (Prod.fst : Y₀ × ℝ → Y₀))
    (fun _ _ ↦ rfl) a0 (s:=s)
  rw [← lintegral_map ((fm.pow_const 2).ennreal_ofReal) Fm]
  exact lintegral_mono' h (le_refl _)

#print axioms hausdorff_map_restrict_le_of_lipschitz_left_inverse
#print axioms hausdorff_graph_projected_square_bound
end
end WassersteinHarmonicMapUniqueness
