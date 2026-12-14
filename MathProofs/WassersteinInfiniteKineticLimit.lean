import MathProofs.WassersteinKineticNonlocalClosure

/-! Divergence of the same nonlocal energy when the kinetic action is
infinite. This direction uses no convexity or chart regularity. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}
local notation "E" => SourceEuclidean d
local notation "X" => Coord d
local notation "Y" => Coord q

theorem euclid_nonlocal_tendsto_top_of_infinite_kinetic
    (hd : 0 < d) {Ω : Set X} (oΩ : IsOpen Ω)
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (a : E → ProbabilityMeasure K) (κ : Kernel X Y) [IsMarkovKernel κ]
    [IsFiniteMeasure ((volume : Measure E).restrict (euclidSourceDomain Ω))]
    [IsFiniteMeasure (phaseMeasure Ω κ)]
    (matchLaw : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel κ x = confinedLaw (a x))
    (hInf : dirichletEnergy Ω κ = ⊤) :
    Tendsto (fun t : ℝ ↦ lmtvDirApprox (euclidSourceDomain Ω) t
      (fun x y ↦ confinedProbabilityDist (a x) (a y)^2)) (𝓝[>] 0) atTop := by
  let F (t : ℝ) := lmtvDirApprox (euclidSourceDomain Ω) t
    (fun x y ↦ confinedProbabilityDist (a x) (a y)^2)
  apply tendsto_atTop.2
  intro r
  by_contra h
  let l := (𝓝[>] (0:ℝ)) ⊓ 𝓟 {t : ℝ | F t < r}
  have hf : ∃ᶠ t : ℝ in 𝓝[>] 0, F t < r :=
    by simpa only [Filter.Frequently, not_lt] using h
  haveI : l.NeBot := frequently_iff_neBot.mp hf
  have B : l.IsBoundedUnder (· ≤ ·) F := by
    refine ⟨r,?_⟩
    change ∀ᶠ t in l, F t ≤ r
    have C : ∀ᶠ t in l, F t < r := (show l ≤ 𝓟 {t | F t < r} from inf_le_right) (by simp)
    exact C.mono fun _ ht ↦ ht.le
  have L : Tendsto (id : ℝ → ℝ) l (𝓝[>] 0) := tendsto_id.mono_left inf_le_left
  have H := finite_kinetic_of_bounded_nonlocal hd oΩ hK neK a κ matchLaw L B
  exact (dirichletEnergy_finite_iff.mpr H).ne hInf

#print axioms euclid_nonlocal_tendsto_top_of_infinite_kinetic
end
end WassersteinHarmonicMapUniqueness
