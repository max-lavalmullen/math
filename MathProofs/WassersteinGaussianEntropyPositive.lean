import MathProofs.WassersteinGaussianEntropyFluxWeak
import Mathlib.Topology.MetricSpace.Thickening

/-! The entropy continuity identity holds on the entire open set of
positive time, by a genuine relatively compact positive-time slice
for each compact source test. -/
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BigOperators ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianSourceEntropy_weakFlux_on_positive {d q : ℕ}
    {Ω : Set (Coord d)} (hΩ : IsOpen Ω)
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {D : Set (Coord q)} (hD : IsCompact D)
    (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    {τ : Coord d → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {R : ℝ} (hR : 0 ≤ R) (hDsq : ∀ y ∈ D, heatNormSq y ≤ R)
    (i : Fin d) (mv : Measurable (v i)) :
    weakDirectionalDerivative volume (Ω ∩ {x | 0 < τ x}) (Pi.single i 1)
      (gaussianSourceEntropy τ κ) (gaussianSourceEntropyFlux τ κ v i) := by
  intro ψ hψ hψC hψS
  by_cases hE : tsupport ψ = ∅
  · have Z : ψ = 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport (by rw [hE]; exact notMem_empty x)
    simp [Z]
  have O : IsOpen (Ω ∩ {x | 0 < τ x}) := hΩ.inter (isOpen_lt continuous_const hτ.continuous)
  obtain ⟨δ,hδ,hsub⟩ := hψC.isCompact.exists_cthickening_subset_open O hψS
  let U := thickening δ (tsupport ψ)
  have hU : IsOpen U := isOpen_thickening
  have inc : closure U ⊆ cthickening δ (tsupport ψ) :=
    closure_thickening_subset_cthickening _ _
  have K : IsCompact (closure U) :=
    hψC.isCompact.cthickening.of_isClosed_subset isClosed_closure inc
  have UV : closure U ⊆ Ω ∩ {x | 0 < τ x} := inc.trans hsub
  have UT : tsupport ψ ⊆ U := self_subset_thickening hδ _
  have UK : (closure U).Nonempty := (Set.nonempty_iff_ne_empty.mpr hE).mono (UT.trans subset_closure)
  obtain ⟨l,hl,hMin⟩ := K.exists_isMinOn UK hτ.continuous.continuousOn
  obtain ⟨r,hr,hMax⟩ := K.exists_isMaxOn UK hτ.continuous.continuousOn
  have htp : 0 < τ l := (UV hl).2
  have htl (x : Coord d) (hx : x ∈ closure U) : τ l ≤ τ x := hMin hx
  have htr (x : Coord d) (hx : x ∈ closure U) : τ x ≤ τ r := hMax hx
  exact gaussianSourceEntropy_weakFlux hΩ.measurableSet hU
    (fun x hx ↦ (UV (subset_closure hx)).1) K hv hD hκ hτ htp (htl r hr) hR htl htr hDsq i mv
    ψ hψ hψC UT

#print axioms gaussianSourceEntropy_weakFlux_on_positive
end
end WassersteinHarmonicMapUniqueness
