import MathProofs.WassersteinLawMeasurability
import MathProofs.WassersteinKineticNonlocalLower

/-! The Markov kernel supplies the required integrability in the sharp
kinetic lower bound, even if a representative off the domain is arbitrary. -/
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

theorem restricted_confined_law_measurable {Z : Type*} [MeasurableSpace Z]
    {S : Set Z} (hK : IsCompact K) (κ : Kernel Z Y)
    (a : Z → P) (matchLaw : ∀ x ∈ S, κ x = confinedLaw (a x)) :
    Measurable (fun x : S ↦ a x.val) := by
  let e : K → Y := Subtype.val
  have em : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe hK.measurableSet
  have hκ : Measurable (fun x : S ↦ κ x.val) := κ.measurable.comp measurable_subtype_coe
  let F : S → Measure K := fun x ↦ (κ x.val).comap e
  have mF : Measurable F := by
    apply Measure.measurable_of_measurable_coe
    intro B mB
    simp_rw [show ∀ x : S, F x B = κ x.val (e '' B) from
      fun x ↦ Measure.comap_apply e em.injective (fun _ hs ↦ em.measurableSet_image.mpr hs) _ mB]
    exact (Measure.measurable_coe (em.measurableSet_image.mpr mB)).comp hκ
  have eq : (fun x : S ↦ ↑(a x.val)) = F := by
    funext x
    simp only [F, matchLaw _ x.property, confinedLaw]
    change (a x.val : Measure K) = ((a x.val : Measure K).map e).comap e
    rw [em.comap_map]
  have mA : Measurable (fun x : S ↦ (a x.val : Measure K)) := eq ▸ mF
  exact mA.subtype_mk

theorem confined_pair_integrable_of_matching_kernel {S : Set X}
    (hS : MeasurableSet S) [IsFiniteMeasure ((ℒ).restrict S)]
    (hK : IsCompact K) (k0 : K.Nonempty) (κ : Kernel X Y)
    (a : X → P) (matchLaw : ∀ x ∈ S, κ x = confinedLaw (a x)) (t : ℝ) :
    Integrable (metricDualPair S t (fun x z ↦
      confinedProbabilityDist (a x) (a (x+t • z))^2)) (dualPairMeasure S) := by
  classical
  let a₀ : P := ⟨Measure.dirac (⟨k0.choose,k0.choose_spec⟩ : K),inferInstance⟩
  let b : X → P := S.piecewise a (fun _ ↦ a₀)
  have mb : Measurable b := by
    change Measurable (fun x ↦ if x ∈ S then a x else a₀)
    exact Measurable.dite (restricted_confined_law_measurable hK κ a matchLaw)
      measurable_const hS
  have bd : ∀ x ∈ S, b x = a x := fun x hx ↦ piecewise_eq_of_mem S a _ hx
  let F (x z : X) := confinedProbabilityDist (b x) (b (x+t • z))^2
  have mF : Measurable (fun p : X × X ↦ F p.1 p.2) :=
    ((confined_dist_measurable hK k0).comp
      ((mb.comp measurable_fst).prodMk
        (mb.comp (measurable_fst.add (measurable_snd.const_smul t))))).pow_const 2
  obtain ⟨B,B0,hB⟩ := confined_metric_sq_bounded hK k0
  have iF := metricDualPair_integrable_of_uniform hS F mF B0
    (fun x z ↦ by rw [show F x z = _ from rfl,Real.norm_of_nonneg (sq_nonneg _)]; exact hB _ _) t
  refine iF.congr ?_
  have hx : ∀ᵐ p : X × X ∂dualPairMeasure S, p.1 ∈ S :=
    (Measure.quasiMeasurePreserving_fst (μ:=(ℒ).restrict S)
      (ν:=(ℒ).restrict (sourceBall d))).ae (ae_restrict_mem hS)
  filter_upwards [hx] with p hp
  by_cases h : p.1+t • p.2 ∈ S
  · simp only [metricDualPair, indicator_of_mem h, F, bd _ hp, bd _ h]
  · simp only [metricDualPair, indicator_of_notMem h]

theorem euclid_kinetic_lower_from_nonlocal_liminf_kernel (hd : 0 < d) (hΩ : IsOpen Ω)
    (hK : IsCompact K) (k0 : K.Nonempty)
    (a : X → P) (μ : Kernel (Coord d) Y)
    [IsMarkovKernel μ] [IsFiniteMeasure U] [IsFiniteMeasure (phaseMeasure Ω μ)]
    (matchLaw : ∀ x ∈ AΩ, euclidSourceKernel μ x = confinedLaw (a x))
    {I : Type*} {l : Filter I} [l.NeBot] {t : I → ℝ} (tz : Tendsto t l (𝓝[>] 0))
    (high : l.IsCoboundedUnder (· ≥ ·) (fun i ↦ lmtvDirApprox AΩ (t i)
      (fun x y ↦ confinedProbabilityDist (a x) (a y)^2))) :
    dirichletEnergy Ω μ ≤ ENNReal.ofReal (liminf (fun i ↦ lmtvDirApprox AΩ (t i)
      (fun x y ↦ confinedProbabilityDist (a x) (a y)^2)) l) :=
  euclid_kinetic_lower_from_nonlocal_liminf hd hΩ hK k0 a μ matchLaw
    (fun t _ ↦ confined_pair_integrable_of_matching_kernel (euclidSourceDomain_open hΩ).measurableSet
      hK k0 (euclidSourceKernel μ) a matchLaw t) tz high

#print axioms restricted_confined_law_measurable
#print axioms confined_pair_integrable_of_matching_kernel
#print axioms euclid_kinetic_lower_from_nonlocal_liminf_kernel
end
end WassersteinHarmonicMapUniqueness
