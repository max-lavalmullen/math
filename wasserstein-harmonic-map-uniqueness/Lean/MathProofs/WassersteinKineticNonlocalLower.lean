import MathProofs.WassersteinActualDualIntegrability
import MathProofs.WassersteinDualPairIntegrability

/-! Lower direction of the kinetic/nonlocal bridge: every finite limit
of the metric nonlocal energies dominates the original kinetic energy. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} {K : Set (Coord q)} {Ω : Set (Coord d)}
local notation "X" => SourceEuclidean d
local notation "Y" => Coord q
local notation "ℒ" => (volume : Measure X)
local notation "AΩ" => euclidSourceDomain Ω
local notation "V" => Measure.restrict ℒ (sourceBall d)
local notation "U" => Measure.restrict ℒ AΩ

theorem finite_kinetic_dual_test_data (hΩ : IsOpen Ω) [IsFiniteMeasure U]
    (a : X → ProbabilityMeasure K) (μ : Kernel (Coord d) Y) [IsMarkovKernel μ]
    (matchLaw : ∀ x ∈ AΩ, euclidSourceKernel μ x = confinedLaw (a x))
    (c : WeakTest Ω q →₀ ℝ) : Nonempty (KineticDualTestData a μ c) := by
  let κ := euclidSourceKernel μ
  letI : IsMarkovKernel κ := inferInstanceAs
    (IsMarkovKernel (μ.comap (EuclideanSpace.measurableEquiv (Fin d))
      (EuclideanSpace.measurableEquiv (Fin d)).measurable))
  obtain ⟨B,T,H,Tay⟩ := euclidJointTest_actual_Taylor c
  have hull : ∀ᵐ z : X ∂V, z ∈ sourceBall d :=
    ae_restrict_mem (sourceBall_compact d).measurableSet
  have b := hull.mono (fun z hz ↦ (H z hz).1)
  have l := hull.mono (fun z hz ↦ (H z hz).2)
  have mφ : Measurable (fun p : X×(X×Y) ↦ kernelJointDirectionalTest (euclidJointTest c) p.1 p.2) :=
    Finset.measurable_fun_sum _ (fun i _ ↦
      ((continuous_source_coord i).measurable.comp measurable_fst).mul
        ((euclidJointTest_continuous c i).measurable.comp measurable_snd))
  obtain ⟨intD,ig,mN,iN⟩ := finite_dual_test_integrability μ c
  have mΩ := (euclidSourceDomain_open hΩ).measurableSet
  have iΔ (t : ℝ) (ht : 0<t) := forwardKernelDQ_swapped_integrable mΩ κ mφ b ht
  exact ⟨⟨B,B,T,b,l,intD,ig,mN,iN,iΔ,fun t ht ↦
    actual_metricDual_integrable mΩ a κ matchLaw (euclidJointTest c) (euclidJointGradient c)
      iN t (iΔ t ht),fun x _ z hz u _ v _ ↦ Tay x z hz u v⟩⟩

theorem euclid_kinetic_lower_from_nonlocal_limit (hd : 0 < d) (hΩ : IsOpen Ω)
    (hK : IsCompact K) (k0 : K.Nonempty)
    (a : X → ProbabilityMeasure K)
    (μ : Kernel (Coord d) Y)
    [IsMarkovKernel μ] [IsFiniteMeasure U] [IsFiniteMeasure (phaseMeasure Ω μ)]
    (matchLaw : ∀ x ∈ AΩ, euclidSourceKernel μ x = confinedLaw (a x))
    (iQ : ∀ t > 0, Integrable (metricDualPair AΩ t (fun x z ↦
      confinedProbabilityDist (a x) (a (x+t • z))^2)) (dualPairMeasure AΩ))
    {I : Type*} {l : Filter I} [l.NeBot] {t : I → ℝ}
    (tz : Tendsto t l (𝓝[>] 0)) {E : ℝ} (e0 : 0 ≤ E)
    (en : Tendsto (fun i ↦ lmtvDirApprox AΩ (t i)
      (fun x y ↦ confinedProbabilityDist (a x) (a y)^2)) l (𝓝 E)) :
    dirichletEnergy Ω μ ≤ ENNReal.ofReal E :=
  euclid_kinetic_lower_from_dual_data hd hΩ hK a μ matchLaw
    iQ
    (fun c ↦ Classical.choice (finite_kinetic_dual_test_data hΩ a μ matchLaw c))
    (tz.eventually self_mem_nhdsWithin) tz e0 en

theorem liminf_cluster_filter {I : Type*} {l : Filter I} [l.NeBot] (f : I → ℝ)
    (low : l.IsBoundedUnder (· ≥ ·) f) (high : l.IsCoboundedUnder (· ≥ ·) f) :
    NeBot (l ⊓ comap f (𝓝 (liminf f l))) := by
  apply inf_neBot_iff_frequently_right.mpr
  intro p hp
  obtain ⟨s,hs,sub⟩ := mem_comap.mp hp
  obtain ⟨ε,ε0,sub'⟩ := Metric.mem_nhds_iff.mp hs
  have A := frequently_lt_of_liminf_lt high
    (show liminf f l < liminf f l + ε from lt_add_of_pos_right _ ε0)
  have B := eventually_lt_of_lt_liminf
    (show liminf f l - ε < liminf f l from sub_lt_self _ ε0) low
  exact (A.and_eventually B).mono (fun i hi ↦ sub (sub' (by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [hi.1,hi.2])))

theorem euclid_kinetic_lower_from_nonlocal_liminf (hd : 0 < d) (hΩ : IsOpen Ω)
    (hK : IsCompact K) (k0 : K.Nonempty)
    (a : X → ProbabilityMeasure K)
    (μ : Kernel (Coord d) Y)
    [IsMarkovKernel μ] [IsFiniteMeasure U] [IsFiniteMeasure (phaseMeasure Ω μ)]
    (matchLaw : ∀ x ∈ AΩ, euclidSourceKernel μ x = confinedLaw (a x))
    (iQ : ∀ t > 0, Integrable (metricDualPair AΩ t (fun x z ↦
      confinedProbabilityDist (a x) (a (x+t • z))^2)) (dualPairMeasure AΩ))
    {I : Type*} {l : Filter I} [l.NeBot] {t : I → ℝ} (tz : Tendsto t l (𝓝[>] 0))
    (high : l.IsCoboundedUnder (· ≥ ·) (fun i ↦ lmtvDirApprox AΩ (t i)
      (fun x y ↦ confinedProbabilityDist (a x) (a y)^2))) :
    dirichletEnergy Ω μ ≤ ENNReal.ofReal (liminf (fun i ↦ lmtvDirApprox AΩ (t i)
      (fun x y ↦ confinedProbabilityDist (a x) (a y)^2)) l) := by
  let f (i : I) := lmtvDirApprox AΩ (t i) (fun x y ↦ confinedProbabilityDist (a x) (a y)^2)
  have nn : ∀ᶠ i in l, 0 ≤ f i := by
    filter_upwards [tz.eventually self_mem_nhdsWithin] with i hi
    unfold f lmtvDirApprox
    exact div_nonneg (integral_nonneg (fun x ↦ integral_nonneg (fun y ↦ sq_nonneg _)))
      (by have H := lmtvCd_pos hd; have ht : 0 < t i := hi; positivity)
  let l' := l ⊓ comap f (𝓝 (liminf f l))
  letI : NeBot l' := liminf_cluster_filter f ⟨0,nn⟩ high
  exact euclid_kinetic_lower_from_nonlocal_limit hd hΩ hK k0 a μ matchLaw iQ
    (tz.mono_left inf_le_left) (le_liminf_of_le high nn)
    (tendsto_iff_comap.mpr inf_le_right)

#print axioms liminf_cluster_filter
#print axioms euclid_kinetic_lower_from_nonlocal_liminf
#print axioms finite_kinetic_dual_test_data
#print axioms euclid_kinetic_lower_from_nonlocal_limit
end
end WassersteinHarmonicMapUniqueness
