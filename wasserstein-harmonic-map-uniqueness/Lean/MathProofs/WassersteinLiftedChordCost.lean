import MathProofs.WassersteinInteriorDirectionalKinetic
import MathProofs.WassersteinLiftedEpigraphDetour
import MathProofs.WassersteinChordProbeTranslation

/-! The same fixed lift applies on a chart for all unit-ball directions.
All three bounds use the actual law at translated endpoints outside
one joint null set. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1550000
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => phaseCoordinatesToEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

theorem actual_lifted_three_chord_cost {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity ((T) ⁻¹' Ω) κ v) (mv : ∀ i, Measurable (v i))
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (a : E → ProbabilityMeasure K)
    (matchLaw : ∀ x ∈ Ω, κ ((T).symm x) = confinedLaw (a x))
    (σ : Measure E) [SFinite σ] {t : ℝ} (ht : 0 < t) (e : E) :
    ∀ᵐ p ∂(ℒ).prod σ, straightInterior Ω p.1 (t • e) →
      straightInterior Ω (p.1+t • e) (t • p.2) →
      straightInterior Ω (p.1+t • p.2) (t • e) →
      confinedProbabilityDist (a p.1) (a (p.1+t • p.2))^2 ≤
        3*(t^2*(chordAverage Ω κ v t p.1 e+
          chordAverage Ω κ v t (p.1+t • e) p.2+
          chordAverage Ω κ v t (p.1+t • p.2) e)) := by
  have N := actual_fixed_direction_interior_chord oΩ bΩ ch hv mv hK neK a matchLaw e ht
  have L := (Measure.quasiMeasurePreserving_fst (μ:=ℒ) (ν:=σ)).ae N
  have R := shifted_source_probe_ae (ν:=σ) (measurable_id.const_smul t) N
  have M := actual_ae_direction_interior_chord oΩ bΩ ch hv mv hK neK a matchLaw ℒ σ le_rfl ht
  have mp : Measurable (fun _ : E ↦ t • e) := measurable_const
  have M' := (chord_probe_preserving ℒ σ mp).quasiMeasurePreserving.ae M
  filter_upwards [L,R,M'] with p l r m hl hm hr
  letI : MetricSpace (ProbabilityMeasure K) := confinedWassersteinMetric hK neK
  have a₁ := l hl
  have a₂ := m hm
  have a₃ := r hr
  have e₁ : p.1+t • e+t • p.2 = p.1+t • p.2+t • e := by abel
  have H := square_metric_three_chord_bound (a p.1) (a (p.1+t • e))
    (a (p.1+t • p.2+t • e)) (a (p.1+t • p.2))
  change confinedProbabilityDist (a p.1) (a (p.1+t • p.2))^2 ≤ _ at H
  have rev : confinedProbabilityDist (a (p.1+t • p.2+t • e)) (a (p.1+t • p.2)) =
      confinedProbabilityDist (a (p.1+t • p.2)) (a (p.1+t • p.2+t • e)) := by
    change dist (a (p.1+t • p.2+t • e)) (a (p.1+t • p.2)) =
      dist (a (p.1+t • p.2)) (a (p.1+t • p.2+t • e))
    exact dist_comm _ _
  change confinedProbabilityDist (a p.1) (a (p.1+t • p.2))^2 ≤
    3*(confinedProbabilityDist (a p.1) (a (p.1+t • e))^2+
      confinedProbabilityDist (a (p.1+t • e)) (a (p.1+t • p.2+t • e))^2+
      confinedProbabilityDist (a (p.1+t • p.2+t • e)) (a (p.1+t • p.2))^2) at H
  rw [rev,← e₁] at H
  change confinedProbabilityDist (a (p.1+t • e)) (a (p.1+t • e+t • p.2))^2 ≤ _ at a₂
  change confinedProbabilityDist (a (p.1+t • p.2)) (a (p.1+t • p.2+t • e))^2 ≤
    t^2*chordAverage Ω κ v t (p.1+t • p.2) e at a₃
  rw [← e₁] at a₃
  refine H.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add a₁ a₂) a₃

#print axioms actual_lifted_three_chord_cost
end
end WassersteinHarmonicMapUniqueness
