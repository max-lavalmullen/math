import MathProofs.WassersteinAveragedCollarProbe
import MathProofs.WassersteinUnitBallIsotropy
import MathProofs.WassersteinBadChordCollar

open MeasureTheory MeasureTheory.Measure Set Filter Function
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1700000
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

def traceProbe (f : E → ℝ) (w : ℝ×E → E) (p : E×E) : ℝ :=
  ∫ u, f (p.1+w (u,p.2)) ∂directionTime

theorem chord_average_le_traceProbe {Ω C : Set E} (mΩ : MeasurableSet Ω)
    (cΩ : C ⊆ Ω) (mC : MeasurableSet C)
    {action : E → E → ℝ} {f : E → ℝ}
    (ma : Measurable (fun p : E×E ↦ action p.1 p.2)) (na : ∀ x z, 0 ≤ action x z)
    (mf : Measurable f) (nf : ∀ x, 0 ≤ f x)
    (dom : ∀ᵐ x ∂(ℒ).restrict Ω, ∀ z : E, action x z ≤ ‖z‖^2*f x)
    (iC : Integrable f ((ℒ).restrict C))
    {σ : Measure E} [IsFiniteMeasure σ] {D : Set (E×E)} (mD : MeasurableSet D)
    {w : ℝ×E → E} (mw : Measurable w)
    (reach : ∀ u ∈ Icc (0:ℝ) 1, ∀ p ∈ D, p.1+w (u,p.2) ∈ C)
    {g : E → E} (mg : Measurable g) {A : ℝ} (nw : ∀ p ∈ D, ‖g p.2‖^2 ≤ A) :
    Integrable (traceProbe f w) (((ℒ).prod σ).restrict D) ∧
    (∫ p in D, traceProbe f w p ∂(ℒ).prod σ) ≤
      (σ univ).toReal*(∫ x in C, f x ∂ℒ) ∧
    (∀ᵐ p ∂((ℒ).prod σ).restrict D,
      (∫ u, Ω.indicator (fun x ↦ action x (g p.2))
          (p.1+w (u,p.2)) ∂directionTime) ≤ A*traceProbe f w p) := by
  let ρ := ((ℒ).prod σ).restrict D
  obtain ⟨I, B⟩ := averaged_collar_probe_integral_le (μ:=ℒ) (ν:=σ) mw mC
    (fun u hu ↦ (ae_restrict_mem mD).mono fun p hp ↦ reach u hu p hp) mf nf iC
  refine ⟨I,B,?_⟩
  have dom' := (ae_restrict_iff' mΩ).mp dom
  let φ (u : ℝ) (p : E×E) := p.1+w (u,p.2)
  let F (u : ℝ) (p : E×E) := action (φ u p) (g p.2)
  let G (u : ℝ) (p : E×E) := A*f (φ u p)
  have mφ : Measurable (uncurry φ) :=
    (measurable_fst.comp measurable_snd).add
      (mw.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have mF : Measurable (uncurry F) :=
    ma.comp (mφ.prodMk (mg.comp (measurable_snd.comp measurable_snd)))
  have mG : Measurable (uncurry G) := (mf.comp mφ).const_mul A
  have per : ∀ᵐ u ∂directionTime, ∀ᵐ p ∂ρ, F u p ≤ G u p := by
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Icc 0 1) measurableSet_Icc] with u hu
    have per' : ∀ᵐ p ∂(ℒ).prod σ, φ u p ∈ Ω → ∀ z : E,
        action (φ u p) z ≤ ‖z‖^2*f (φ u p) :=
      shifted_source_probe_ae (ν:=σ) (mw.comp (measurable_const.prodMk measurable_id)) dom'
    filter_upwards [ae_mono Measure.restrict_le_self per', ae_restrict_mem mD] with p hp hd
    exact (hp (cΩ (reach u hu p hd)) _).trans (mul_le_mul_of_nonneg_right (nw p hd) (nf _))
  have mm : MeasurableSet {a : ℝ × (E×E) | F a.1 a.2 ≤ G a.1 a.2} := measurableSet_le mF mG
  have ps : ∀ᵐ p ∂ρ, ∀ᵐ u ∂directionTime, F u p ≤ G u p :=
    (ae_ae_comm (p:=fun u p ↦ F u p ≤ G u p) mm).mp per
  have iF : ∀ᵐ p ∂ρ, Integrable (fun u ↦ f (φ u p)) directionTime := by
    -- Obtain absolute integrability first on the time-first product.
    have h : ∀ᵐ u ∂directionTime, Integrable (fun p ↦ f (φ u p)) ρ ∧
        (∫ p, f (φ u p) ∂ρ) ≤ (σ univ).toReal*(∫ x in C, f x ∂ℒ) := by
      filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Icc 0 1) measurableSet_Icc] with u hu
      exact restricted_chord_probe_integral_le (mw.comp (measurable_const.prodMk measurable_id))
        mC ((ae_restrict_mem mD).mono fun p hp ↦ reach u hu p hp) mf nf iC
    have J : Integrable (uncurry (fun u : ℝ ↦ fun p : E×E ↦ f (φ u p))) (directionTime.prod ρ) := by
      apply (integrable_prod_iff (mf.comp mφ).aestronglyMeasurable).mpr
      refine ⟨h.mono (fun _ H ↦ H.1),?_⟩
      apply Integrable.of_bound (mf.comp mφ).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
        ((σ univ).toReal*(∫ x in C, f x ∂ℒ))
      filter_upwards [h] with u hu
      change ‖∫ p, ‖f (φ u p)‖ ∂ρ‖ ≤ _
      simp_rw [Real.norm_of_nonneg (nf _)]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ nf _)]
      exact hu.2
    exact ((integrable_prod_iff ((mf.comp mφ).comp measurable_swap).aestronglyMeasurable).mp J.swap).1
  filter_upwards [ps,iF,ae_restrict_mem mD] with p hp ip hD
  have iG : Integrable (G · p) directionTime := ip.const_mul A
  have iA := iG.mono' (mF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (hp.mono fun u h ↦ (Real.norm_of_nonneg (na _ _)).trans_le h)
  have aeEq : (fun u ↦ Ω.indicator (fun x ↦ action x (g p.2)) (φ u p))
      =ᵐ[directionTime] (F · p) := by
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Icc 0 1) measurableSet_Icc] with u hu
    exact indicator_of_mem (cΩ (reach u hu p hD)) _
  change (∫ u, Ω.indicator (fun x ↦ action x (g p.2)) (φ u p) ∂directionTime) ≤ _
  rw [integral_congr_ae aeEq]
  exact (integral_mono_ae iA iG hp).trans_eq (integral_const_mul _ _)

#print axioms chord_average_le_traceProbe
end
end WassersteinHarmonicMapUniqueness
