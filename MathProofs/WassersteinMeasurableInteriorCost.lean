import MathProofs.WassersteinStraightSegment
import MathProofs.WassersteinKineticMeasurableLower

/-! A matching compact law makes the straight-interior pair inequality
Borel even when the representative outside the source is not measurable. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1300000
variable {d q : ℕ}
local notation "E" => SourceEuclidean d
local notation "Y" => Coord q

theorem confined_law_compl_zero {K : Set Y} (hK : IsCompact K) (a : ProbabilityMeasure K) :
    confinedLaw a Kᶜ = 0 := by
  rw [confinedLaw,Measure.map_apply measurable_subtype_coe hK.measurableSet.compl]
  have eq : (Subtype.val : K → Y) ⁻¹' Kᶜ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx x.property
  rw [eq,measure_empty]

theorem measurable_straight_kernel_inequality {Ω : Set E} (oΩ : IsOpen Ω)
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (κ : Kernel E Y) (a : E → ProbabilityMeasure K)
    (matchLaw : ∀ x ∈ Ω, κ x = confinedLaw (a x))
    {w : E×E → E} (cw : Continuous w)
    {B : E×E → ℝ≥0∞} (mB : Measurable B) :
    MeasurableSet {p : E×E | straightInterior Ω p.1 (w p) →
      wassersteinSquared (κ p.1) (κ (p.1+w p)) ≤ B p} := by
  classical
  let a₀ : ProbabilityMeasure K := ⟨Measure.dirac (⟨neK.choose,neK.choose_spec⟩ : K),inferInstance⟩
  let b : E → ProbabilityMeasure K := Ω.piecewise a (fun _ ↦ a₀)
  have mb : Measurable b := by
    change Measurable (fun x ↦ if x ∈ Ω then a x else a₀)
    exact Measurable.dite (restricted_confined_law_measurable hK κ a matchLaw)
      measurable_const oΩ.measurableSet
  have eb : ∀ x ∈ Ω, b x = a x := fun x hx ↦ piecewise_eq_of_mem Ω a _ hx
  have ms : MeasurableSet {p : E×E | straightInterior Ω p.1 (w p)} :=
    (straightInterior_open oΩ).measurableSet.preimage (continuous_fst.prodMk cw).measurable
  let C (p : E×E) := ENNReal.ofReal (confinedProbabilityDist (b p.1) (b (p.1+w p))^2)
  have mc : Measurable C :=
    (((confined_dist_measurable hK neK).comp ((mb.comp measurable_fst).prodMk
      (mb.comp (measurable_fst.add cw.measurable)))).pow_const 2).ennreal_ofReal
  have eq : {p : E×E | straightInterior Ω p.1 (w p) →
      wassersteinSquared (κ p.1) (κ (p.1+w p)) ≤ B p} =
      {p : E×E | straightInterior Ω p.1 (w p)}ᶜ ∪ {p : E×E | C p ≤ B p} := by
    ext p
    change (straightInterior Ω p.1 (w p) → _) ↔ ¬straightInterior Ω p.1 (w p) ∨ C p ≤ B p
    by_cases hp : straightInterior Ω p.1 (w p)
    · rw [matchLaw _ (straightInterior_start hp),matchLaw _ (straightInterior_end hp),
        confined_wassersteinSquared_eq_ofReal hK]
      simp [hp,C,eb _ (straightInterior_start hp),eb _ (straightInterior_end hp)]
    · simp [hp]
  rw [eq]
  exact ms.compl.union (measurableSet_le mc mB)

#print axioms confined_law_compl_zero
#print axioms measurable_straight_kernel_inequality
end
end WassersteinHarmonicMapUniqueness
