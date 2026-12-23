import MathProofs.WassersteinRationalPlaqueGeometry
import MathProofs.WassersteinPlaqueEndpointAgreement

/-! For a fixed positive displacement, bind both endpoints to the
genuine line laws simultaneously on every rational slab. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness

theorem a_e_rational_plaque_dispatch {X E H : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace E] {μ : Measure X} [SFinite μ]
    {A : X×ℝ → E} (cA : Continuous A) {Ω : Set E} (oΩ : IsOpen Ω)
    {h : ℝ} (h0 : 0 ≤ h) (law : X → ℝ → H) (P : X → ℝ → H → H → Prop)
    (mP : MeasurableSet {z : X×ℝ |
      (∀ t ∈ Icc z.2 (z.2+h), A (z.1,t) ∈ Ω) → P z.1 z.2 (law z.1 z.2) (law z.1 (z.2+h))})
    (onPlaque : ∀ p q : ℚ, (p:ℝ) < (q:ℝ) →
      let B := {x : X | ∀ t ∈ Icc (p:ℝ) (q:ℝ), A (x,t) ∈ Ω}
      ∀ᵐ x ∂μ.restrict B, ∃ β : ℝ → H,
        (∀ᵐ u ∂((volume : Measure ℝ).restrict (Ioc 0 ((q:ℝ)-(p:ℝ)))),
          β u = law x (u+(p:ℝ))) ∧
        ∀ t : ℝ, (p:ℝ) < t → t+h < (q:ℝ) →
          P x t (β (t-(p:ℝ))) (β (t+h-(p:ℝ)))) :
    ∀ᵐ z ∂μ.prod (volume : Measure ℝ),
      (∀ t ∈ Icc z.2 (z.2+h), A (z.1,t) ∈ Ω) → P z.1 z.2 (law z.1 z.2) (law z.1 (z.2+h)) := by
  have per (j : ℚ×ℚ) :
      ∀ᵐ x ∂μ, (∀ t ∈ Icc (j.1:ℝ) (j.2:ℝ), A (x,t) ∈ Ω) →
        ∀ᵐ t ∂(volume : Measure ℝ), (j.1:ℝ) < t → t+h < (j.2:ℝ) →
          P x t (law x t) (law x (t+h)) := by
    let B := {x : X | ∀ t ∈ Icc (j.1:ℝ) (j.2:ℝ), A (x,t) ∈ Ω}
    have mB : MeasurableSet B := (isOpen_continuous_closed_line_slab cA oΩ _ _).measurableSet
    apply (ae_restrict_iff' mB).mp
    by_cases pq : (j.1:ℝ) < (j.2:ℝ)
    · filter_upwards [onPlaque j.1 j.2 pq] with x hx
      obtain ⟨β,eq,bound⟩ := hx
      filter_upwards [a_e_two_shifted_plaque_endpoints eq (j.1:ℝ) h] with t ht pt tq
      have lo : t-(j.1:ℝ) ∈ Ioc 0 ((j.2:ℝ)-(j.1:ℝ)) :=
        ⟨by linarith,by linarith⟩
      have hi : t+h-(j.1:ℝ) ∈ Ioc 0 ((j.2:ℝ)-(j.1:ℝ)) :=
        ⟨by linarith,by linarith⟩
      have e := ht lo hi
      simpa only [e.1,e.2,sub_add_cancel] using bound t pt tq
    · exact ae_of_all _ fun x ↦ ae_of_all _ fun t pt tq ↦ False.elim (pq (by linarith))
  apply (ae_prod_iff_ae_ae mP).mpr
  filter_upwards [ae_all_iff.mpr per] with x hx
  have al : ∀ᵐ t ∂(volume : Measure ℝ), ∀ j : ℚ×ℚ,
      (∀ u ∈ Icc (j.1:ℝ) (j.2:ℝ), A (x,u) ∈ Ω) →
      (j.1:ℝ) < t → t+h < (j.2:ℝ) → P x t (law x t) (law x (t+h)) := by
    apply ae_all_iff.mpr
    intro j
    by_cases H : ∀ u ∈ Icc (j.1:ℝ) (j.2:ℝ), A (x,u) ∈ Ω
    · exact (hx j H).mono fun t ht _ ↦ ht
    · exact ae_of_all _ fun _ hh ↦ False.elim (H hh)
  filter_upwards [al] with t H inside
  obtain ⟨p,q,pt,tq,slab⟩ := continuous_closed_line_segment_rational_slab cA oΩ
    (le_add_of_nonneg_right h0) inside
  exact H (p,q) slab pt tq

#print axioms a_e_rational_plaque_dispatch
end WassersteinHarmonicMapUniqueness
