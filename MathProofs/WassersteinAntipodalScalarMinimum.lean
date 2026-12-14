import MathProofs.WassersteinAntipodalTrace
import MathProofs.WassersteinAntipodalAdmissible

/-! The Wasserstein part of the singular example reduces exactly to the
scalar two-component harmonic Dirichlet minimum. This file does not
construct the disk's harmonic extensions or prove the scalar trace theorem. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1500000

def ScalarSegmentEnergyLower {d q : ℕ} {I : Type*}
    (Ω : Set (Coord d)) (F : Filter I) (path : Coord d → I → Coord d)
    (bdry : Coord d → Coord q) (E : ℝ≥0∞) : Prop :=
  ∀ (w : Coord d → Coord q) (G : Fin d → Fin q → Coord d → ℝ),
    (∀ i j, weakDirectionalDerivative volume Ω (Pi.single i 1) (fun x ↦ w x j) (G i j)) →
    (∀ i j, Integrable (fun x ↦ (G i j x)^2) (volume.restrict Ω)) →
    (∀ᵐ ξ ∂boundarySurface Ω, ∀ j : Fin q,
      Tendsto (fun n ↦ w (path ξ n) j) F (𝓝 (bdry ξ j))) →
    E ≤ ENNReal.ofReal ((1/2:ℝ)*∑ i : Fin d, ∑ j : Fin q, ∫ x in Ω,(G i j x)^2)

theorem kinetic_minimum_ge_scalar_trace_lower {d q : ℕ} {I : Type*}
    {Ω : Set (Coord d)} (hΩ : IsOpen Ω) (fin : volume Ω < ⊤)
    {S : Set (Coord q)} (hS : IsCompact S)
    {F : Filter I} {path : Coord d → I → Coord d}
    {g κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel g] [IsMarkovKernel κ]
    (hκ : SegmentClass Ω S F path g κ) (sκ : ∀ x, κ x Sᶜ = 0) (sg : ∀ x, g x Sᶜ = 0)
    {E : ℝ≥0∞} (h : ScalarSegmentEnergyLower Ω F path (fun x j ↦ coordinateRMS (g x) j) E) :
    E ≤ dirichletEnergy Ω κ := by
  unfold dirichletEnergy
  apply le_iInf
  rintro ⟨v,hv⟩
  let u (i : Fin d) := (hv.1 i).mk (v i)
  have m (i : Fin d) : Measurable (u i) := (hv.1 i).stronglyMeasurable_mk.measurable
  have ae : ∀ᵐ p ∂phaseMeasure Ω κ, ∀ i, v i p = u i p :=
    ae_all_iff.mpr fun i ↦ (hv.1 i).ae_eq_mk
  have H := kinetic_coordinateRMS_full_projected_energy hΩ fin (admissibleVelocity_congr hv ae) m hS sκ
  have T := coordinateRMS_segmentClass_trace hS hκ sκ sg
  exact ((h _ _ H.1 H.2.1 T).trans H.2.2).trans_eq (kineticAction_congr_fields ae).symm

theorem antipodal_minimal_of_scalar_trace_lower {d q : ℕ} {I : Type*}
    {Ω : Set (Coord d)} (hΩ : IsOpen Ω) (fin : volume Ω < ⊤)
    {S : Set (Coord q)} (hS : IsCompact S)
    {F : Filter I} {path : Coord d → I → Coord d}
    {g : Kernel (Coord d) (Coord q)} [IsMarkovKernel g] (sg : ∀ x, g x Sᶜ = 0)
    {a : Coord d → Coord q} (ha : ContDiff ℝ 1 a) (sep : ∀ x∈Ω, a x ≠ -a x)
    (su : ∀ x, antipodalKernel a ha.continuous.measurable x Sᶜ = 0)
    (tg : SegmentClass Ω S F path g (antipodalKernel a ha.continuous.measurable))
    (fa : (∫⁻ x in Ω,ENNReal.ofReal (atomPathDensity a x)) < ⊤)
    (h : ScalarSegmentEnergyLower Ω F path (fun x j ↦ coordinateRMS (g x) j)
      ((1/2 : ℝ≥0∞) * ∫⁻ x in Ω,ENNReal.ofReal (atomPathDensity a x))) :
    dirichletEnergy Ω (antipodalKernel a ha.continuous.measurable) =
      (1/2 : ℝ≥0∞) * ∫⁻ x in Ω,ENNReal.ofReal (atomPathDensity a x) ∧
    ∀ (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ], SegmentClass Ω S F path g κ →
      (∀ x, κ x Sᶜ = 0) → dirichletEnergy Ω (antipodalKernel a ha.continuous.measurable) ≤
        dirichletEnergy Ω κ := by
  have lo := kinetic_minimum_ge_scalar_trace_lower hΩ fin hS tg su sg h
  have hi := (dirichletEnergy_le_action (atomVelocity_admissible hΩ.measurableSet ha sep fa)).trans_eq
    (exact_antipodal_kineticAction hΩ.measurableSet ha sep)
  exact ⟨le_antisymm hi lo, fun κ _ t s ↦ hi.trans
    (kinetic_minimum_ge_scalar_trace_lower hΩ fin hS t s sg h)⟩

#print axioms kinetic_minimum_ge_scalar_trace_lower
#print axioms antipodal_minimal_of_scalar_trace_lower
end
end WassersteinHarmonicMapUniqueness
