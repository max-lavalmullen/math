import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The lifted interior detour translates each source slice. Its probes
preserve full product volume and never increase restricted volume. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness

theorem chord_probe_preserving {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
    [Add E] [MeasurableAdd₂ E] (μ : Measure E) (ν : Measure Z) [SFinite μ] [SFinite ν]
    [μ.IsAddRightInvariant] {w : Z → E} (mw : Measurable w) :
    MeasurePreserving (fun p : E×Z ↦ (p.1+w p.2,p.2)) (μ.prod ν) (μ.prod ν) := by
  have mid : MeasurePreserving (fun p : Z×E ↦ (p.1,p.2+w p.1)) (ν.prod μ) (ν.prod μ) := by
    apply MeasurePreserving.skew_product (g:=fun z x ↦ x+w z) (MeasurePreserving.id ν)
      (measurable_snd.add (mw.comp measurable_fst))
    exact ae_of_all _ fun z ↦ (measurePreserving_add_right μ (w z)).map_eq
  exact (measurePreserving_swap.comp mid).comp measurePreserving_swap

theorem shifted_source_probe_ae {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
    [Add E] [MeasurableAdd₂ E] {μ : Measure E} {ν : Measure Z} [SFinite μ] [SFinite ν]
    [μ.IsAddRightInvariant] {w : Z → E} (mw : Measurable w)
    {P : E → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ p : E×Z ∂μ.prod ν, P (p.1+w p.2) := by
  have hp := (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ν)).ae h
  exact (chord_probe_preserving μ ν mw).quasiMeasurePreserving.ae hp

theorem restricted_chord_probe_integral_le {E Z : Type*}
    [MeasurableSpace E] [MeasurableSpace Z] [Add E] [MeasurableAdd₂ E]
    {μ : Measure E} {ν : Measure Z} [SFinite μ] [IsFiniteMeasure ν]
    [μ.IsAddRightInvariant] {w : Z → E} (mw : Measurable w)
    {D : Set (E×Z)} {C : Set E} (mC : MeasurableSet C)
    (reach : ∀ᵐ p ∂(μ.prod ν).restrict D, p.1+w p.2 ∈ C)
    {f : E → ℝ} (mf : Measurable f) (nn : ∀ x, 0 ≤ f x)
    (int : Integrable f (μ.restrict C)) :
    Integrable (fun p : E×Z ↦ f (p.1+w p.2)) ((μ.prod ν).restrict D) ∧
    (∫ p in D, f (p.1+w p.2) ∂μ.prod ν) ≤
      (ν univ).toReal*(∫ x in C, f x ∂μ) := by
  let Q : E×Z → E := fun p ↦ p.1+w p.2
  have mQ : Measurable Q := measurable_fst.add (mw.comp measurable_snd)
  have eq : (μ.prod ν).map Q = (ν univ) • μ := by
    change (μ.prod ν).map (Prod.fst ∘ fun p ↦ (p.1+w p.2,p.2)) = _
    rw [← Measure.map_map measurable_fst (chord_probe_preserving μ ν mw).measurable,
      (chord_probe_preserving μ ν mw).map_eq,Measure.map_fst_prod]
  let ρ := (μ.prod ν).restrict D
  have sub : ρ.map Q ≤ (ν univ) • μ :=
    (Measure.map_mono Measure.restrict_le_self mQ).trans_eq eq
  have sup : ∀ᵐ x ∂ρ.map Q, x ∈ C := (ae_map_iff mQ.aemeasurable mC).mpr reach
  have dom : ρ.map Q ≤ (ν univ) • μ.restrict C := by
    calc
      _ = (ρ.map Q).restrict C := (restrict_eq_self_of_ae_mem sup).symm
      _ ≤ ((ν univ) • μ).restrict C := Measure.restrict_mono Subset.rfl sub
      _ = _ := Measure.restrict_smul _ _ _
  have it : Integrable f ((ν univ) • μ.restrict C) :=
    int.smul_measure (measure_ne_top _ _)
  have localInt : Integrable (fun p : E×Z ↦ f (Q p)) ρ :=
    (it.mono_measure dom).comp_measurable mQ
  refine ⟨localInt,?_⟩
  have H := integral_mono_measure dom (ae_of_all _ nn) it
  rw [integral_smul_measure] at H
  change (∫ p, f (Q p) ∂ρ) ≤ _
  rw [← integral_map mQ.aemeasurable mf.aestronglyMeasurable]
  simpa only [smul_eq_mul] using H

#print axioms chord_probe_preserving
#print axioms shifted_source_probe_ae
#print axioms restricted_chord_probe_integral_le
end WassersteinHarmonicMapUniqueness
