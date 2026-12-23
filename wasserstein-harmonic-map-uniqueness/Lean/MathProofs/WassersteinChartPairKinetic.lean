import MathProofs.WassersteinActualInteriorPairDispatch
import MathProofs.WassersteinMeasurableInteriorCost
import MathProofs.WassersteinDirectionalChordAction
import MathProofs.WassersteinPlaqueArcLength

/-! Discharge the measurable-pair condition in the actual plaque theorem,
then push the estimate to genuine Euclidean source volume. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2200000
variable {d q : ℕ} {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {μ : Measure Z} [SFinite μ]
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => phaseCoordinatesToEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem chordAverage_eq_unrestricted {Ω : Set E} (κ : Kernel X Y) (v : Fin (d+1) → P → Y)
    {h : ℝ} {x e : E} (inside : straightInterior Ω x (h • e)) :
    chordAverage Ω κ v h x e = chordAverage univ κ v h x e := by
  unfold chordAverage directionTime
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ))
    (s:=Icc (0:ℝ) 1) measurableSet_Icc] with u hu
  have hp : x+(u*h) • e ∈ Ω := by simpa only [smul_smul] using inside u hu
  rw [indicator_of_mem hp,indicator_of_mem (mem_univ _)]

theorem chordAverage_line_interval {A : Z×ℝ → E} {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    (κ : Kernel X Y) (v : Fin (d+1) → P → Y) (p : Z×ℝ) {h : ℝ} (h0 : 0 < h) :
    (∫ u in Ioc p.2 (p.2+h), chordAction κ v (A (p.1,u)) e) =
      h*chordAverage univ κ v h (A p) e := by
  rw [plaque_arclength_to_unit_action (fun u ↦ chordAction κ v (A (p.1,u)) e) p.2 h0]
  unfold chordAverage directionTime
  simp only [indicator_univ, straight_chord_line line p.1 p.2]

theorem euclidean_chord_from_chart {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity ((T) ⁻¹' Ω) κ v) (mv : ∀ i, Measurable (v i))
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (a : E → ProbabilityMeasure K)
    (matchLaw : ∀ x ∈ Ω, κ ((T).symm x) = confinedLaw (a x))
    {A : Z×ℝ → E} (hA : MeasurePreserving A ν ℒ) (cA : Continuous A) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {h : ℝ} (h0 : 0 < h) :
    ∀ᵐ x ∂ℒ, straightInterior Ω x (h • e) →
      confinedProbabilityDist (a x) (a (x+h • e))^2 ≤ h^2*chordAverage Ω κ v h x e := by
  let F := κ.comap (T).symm (T).symm.continuous.measurable
  have mF : ∀ x ∈ Ω, F x = confinedLaw (a x) := matchLaw
  have sup : ∀ᵐ x ∂(volume.restrict ((T) ⁻¹' Ω)), κ x Kᶜ = 0 := by
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure X))
      (oΩ.measurableSet.preimage (T).continuous.measurable)] with x hx
    have E₁ := matchLaw ((T) x) hx
    rw [(T).symm_apply_apply] at E₁
    rw [E₁,confined_law_compl_zero hK]
  let Good (x : E) : Prop := straightInterior Ω x (h • e) →
    wassersteinSquared (F x) (F (x+h • e)) ≤ ENNReal.ofReal (h^2*chordAverage univ κ v h x e)
  have mB : Measurable (fun p : E×E ↦ ENNReal.ofReal
      (h^2*chordAverage univ κ v h p.1 p.2)) :=
    ((chordAverage_measurable MeasurableSet.univ κ mv h).const_mul _).ennreal_ofReal
  have mg0 := measurable_straight_kernel_inequality oΩ hK neK F a mF
    (w:=fun p : E×E ↦ h • p.2) (continuous_snd.const_smul _) mB
  have mg : MeasurableSet {x | Good x} :=
    mg0.preimage (measurable_id.prodMk (measurable_const (a:=e)))
  have eq (p : Z×ℝ) :
      (∀ u ∈ Icc p.2 (p.2+h), A (p.1,u) ∈ Ω) ↔ straightInterior Ω (A p) (h • e) := by
    simpa only [Prod.mk.eta] using (straightInterior_iff_line line p.1 p.2 h0).symm
  have eqE (p : Z×ℝ) :
      h*(∫ u in Ioc p.2 (p.2+h), chordAction κ v (A (p.1,u)) e) =
        h^2*chordAverage univ κ v h (A p) e := by
    rw [chordAverage_line_interval line κ v p h0]
    ring
  have eqP (p : Z×ℝ) :
      ((∀ u ∈ Icc p.2 (p.2+h), A (p.1,u) ∈ Ω) →
        wassersteinSquared (F (A p)) (F (A (p.1,p.2+h))) ≤
          ENNReal.ofReal (h*(∫ u in Ioc p.2 (p.2+h), chordAction κ v (A (p.1,u)) e))) ↔ Good (A p) := by
    rw [eq p,eqE p,straight_chord_line line]
  have mP : MeasurableSet {p : Z×ℝ |
      (∀ u ∈ Icc p.2 (p.2+h), A (p.1,u) ∈ Ω) →
        wassersteinSquared (F (A p)) (F (A (p.1,p.2+h))) ≤
          ENNReal.ofReal (h*(∫ u in Ioc p.2 (p.2+h), chordAction κ v (A (p.1,u)) e))} := by
    convert mg.preimage cA.measurable using 1
    exact Set.ext eqP
  have onChart := actual_line_interior_pair_dispatch oΩ bΩ ch hv mv hK neK sup
    hA line cA h0.le mP
  have onVol : ∀ᵐ x ∂ℒ, Good x := by
    rw [← hA.map_eq]
    apply (ae_map_iff hA.measurable.aemeasurable mg).mpr
    filter_upwards [onChart] with p hp
    exact (eqP p).mp hp
  filter_upwards [onVol] with x hx inn
  have J := hx inn
  rw [mF _ (straightInterior_start inn),mF _ (straightInterior_end inn),
    confined_wassersteinSquared_eq_ofReal hK,← chordAverage_eq_unrestricted κ v inn] at J
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (sq_nonneg _) (chordAverage_nonneg Ω κ v h x e))).mp J

#print axioms chordAverage_eq_unrestricted
#print axioms chordAverage_line_interval
#print axioms euclidean_chord_from_chart
end
end WassersteinHarmonicMapUniqueness
