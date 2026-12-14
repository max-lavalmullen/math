import MathProofs.WassersteinKineticMeasurableLower

/-! A one-sided comparison at the true kinetic minimum closes the full
metric-energy limit, including a possibly signed vanishing error. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} {K : Set (Coord q)} {Ω : Set (Coord d)}
local notation "X" => SourceEuclidean d
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K
local notation "ℒ" => (volume : Measure X)
local notation "AΩ" => euclidSourceDomain Ω
local notation "U" => Measure.restrict ℒ AΩ

theorem euclid_nonlocal_limit_from_asymptotic_upper (hd : 0 < d) (hΩ : IsOpen Ω)
    (hK : IsCompact K) (k0 : K.Nonempty)
    (a : X → P) (μ : Kernel (Coord d) Y)
    [IsMarkovKernel μ] [IsFiniteMeasure U] [IsFiniteMeasure (phaseMeasure Ω μ)]
    (matchLaw : ∀ x ∈ AΩ, euclidSourceKernel μ x = confinedLaw (a x))
    {I : Type*} {l : Filter I} [l.NeBot] {t s : I → ℝ} (tz : Tendsto t l (𝓝[>] 0))
    (hs : Tendsto s l (𝓝 0))
    (up : ∀ᶠ i in l, lmtvDirApprox AΩ (t i) (fun x y ↦ confinedProbabilityDist (a x) (a y)^2)
      ≤ (dirichletEnergy Ω μ).toReal + s i) :
    Tendsto (fun i ↦ lmtvDirApprox AΩ (t i) (fun x y ↦ confinedProbabilityDist (a x) (a y)^2))
      l (𝓝 ((dirichletEnergy Ω μ).toReal)) := by
  let f (i : I) := lmtvDirApprox AΩ (t i) (fun x y ↦ confinedProbabilityDist (a x) (a y)^2)
  let E := (dirichletEnergy Ω μ).toReal
  have nn : ∀ᶠ i in l, 0 ≤ f i := by
    filter_upwards [tz.eventually self_mem_nhdsWithin] with i hi
    unfold f lmtvDirApprox
    exact div_nonneg (integral_nonneg (fun x ↦ integral_nonneg (fun y ↦ sq_nonneg _)))
      (by have c := lmtvCd_pos hd; have ht : 0<t i := hi; positivity)
  have up' : ∀ᶠ i in l, f i ≤ E+1 := by
    filter_upwards [up,hs.eventually_lt_const zero_lt_one] with i hi hsi
    exact hi.trans (add_le_add_left hsi.le _)
  have bHi : l.IsBoundedUnder (· ≤ ·) f := ⟨E+1,up'⟩
  have bLo : l.IsBoundedUnder (· ≥ ·) f := ⟨0,nn⟩
  have high := bHi.isCoboundedUnder_ge
  have H := euclid_kinetic_lower_from_nonlocal_liminf_kernel hd hΩ hK k0 a μ matchLaw tz high
  have liminf0 : 0 ≤ liminf f l := le_liminf_of_le high nn
  have low : E ≤ liminf f l := by
    have J := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
    simpa only [E,ENNReal.toReal_ofReal liminf0,f] using J
  have L : limsup f l ≤ E := by
    by_contra! c
    let ε := (limsup f l-E)/2
    have ep : 0 < ε := by dsimp [ε]; linarith
    have ev : ∀ᶠ i in l, f i ≤ E+ε := by
      filter_upwards [up,hs.eventually_lt_const ep] with i hi hs'
      exact hi.trans (add_le_add_left hs'.le _)
    have J := limsup_le_of_le bLo.isCoboundedUnder_le ev
    dsimp [ε] at J
    linarith only [J,c]
  exact tendsto_of_le_liminf_of_limsup_le low L bHi bLo

theorem finite_kinetic_of_bounded_nonlocal (hd : 0 < d) (hΩ : IsOpen Ω)
    (hK : IsCompact K) (k0 : K.Nonempty)
    (a : X → P) (μ : Kernel (Coord d) Y)
    [IsMarkovKernel μ] [IsFiniteMeasure U] [IsFiniteMeasure (phaseMeasure Ω μ)]
    (matchLaw : ∀ x ∈ AΩ, euclidSourceKernel μ x = confinedLaw (a x))
    {I : Type*} {l : Filter I} [l.NeBot] {t : I → ℝ} (tz : Tendsto t l (𝓝[>] 0))
    (up : l.IsBoundedUnder (· ≤ ·) (fun i ↦ lmtvDirApprox AΩ (t i)
      (fun x y ↦ confinedProbabilityDist (a x) (a y)^2))) :
    ∃ v, AdmissibleVelocity Ω μ v := by
  apply dirichletEnergy_finite_iff.mp
  exact (euclid_kinetic_lower_from_nonlocal_liminf_kernel hd hΩ hK k0 a μ matchLaw
    tz up.isCoboundedUnder_ge).trans_lt ENNReal.ofReal_lt_top

#print axioms finite_kinetic_of_bounded_nonlocal
#print axioms euclid_nonlocal_limit_from_asymptotic_upper
end
end WassersteinHarmonicMapUniqueness
