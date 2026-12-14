import MathProofs.WassersteinKernelDualAction
import MathProofs.WassersteinKineticEuclideanSource

/-! Assemble the exact finite kinetic lower bound using smooth dual test
data. The remaining hypotheses are bounds, integrability and law
identification, not an assumed convergence of the energy or of any test. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} {K : Set (Coord q)} {Ω : Set (Coord d)}
local notation "X" => SourceEuclidean d
local notation "Y" => Coord q
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "ℒ" => (volume : Measure X)
local notation "V" => Measure.restrict ℒ (sourceBall d)
local notation "AΩ" => euclidSourceDomain Ω
local notation "U" => Measure.restrict ℒ AΩ
local notation "eH" => dualEuclidean q

structure KineticDualTestData (a : X → ProbabilityMeasure K)
    (μ : Kernel (Coord d) Y) (c : WeakTest Ω q →₀ ℝ) where
  B : ℝ
  L : ℝ≥0
  T : ℝ
  bd : ∀ᵐ z ∂V, ∀ p, ‖kernelJointDirectionalTest (euclidJointTest c) z p‖ ≤ B
  lip : ∀ᵐ z ∂V, LipschitzWith L (kernelJointDirectionalTest (euclidJointTest c) z)
  intD : Integrable (fun p : X×(X×Y) ↦ ∑ i, p.1 i * euclidJointDerivative c i p.2 (p.1,0))
    ((V).prod ((U).compProd (euclidSourceKernel μ)))
  ig : Integrable (fun p : X×(X×Y) ↦ ‖directionSum (euclidJointGradient c p.2) p.1‖^2)
    ((V).prod ((U).compProd (euclidSourceKernel μ)))
  mN : Measurable (fun p : X×X ↦ kernelDualPenalty (euclidSourceKernel μ) (euclidJointGradient c) p.1 p.2)
  iN : Integrable (fun p : X×X ↦ kernelDualPenalty (euclidSourceKernel μ) (euclidJointGradient c) p.1 p.2)
    (dualPairMeasure AΩ)
  iΔ : ∀ t > 0, Integrable (fun p : X×X ↦ forwardKernelDQ AΩ (euclidSourceKernel μ)
      (kernelJointDirectionalTest (euclidJointTest c)) t p.swap) (dualPairMeasure AΩ)
  iD : ∀ t > 0, Integrable (metricDualPair AΩ t (fun x z ↦
      metricDualDelta a (metricLiftTest (euclidJointTest c)) t x z -
        metricDualNorm a (metricLiftGradient (euclidJointGradient c)) x z)) (dualPairMeasure AΩ)
  Tay : ∀ x ∈ AΩ, ∀ z ∈ sourceBall d, ∀ u ∈ eH '' K, ∀ v ∈ eH '' K,
     metricLiftTest (euclidJointTest c) x z v-metricLiftTest (euclidJointTest c) x z u -
       ⟪metricLiftGradient (euclidJointGradient c) x z u,v-u⟫_ℝ ≤ T*‖v-u‖^2

theorem euclid_kinetic_lower_from_dual_data (hd : 0 < d) (hΩ : IsOpen Ω)
    (hK : IsCompact K) (a : X → ProbabilityMeasure K) (μ : Kernel (Coord d) Y)
    [IsMarkovKernel μ] [IsFiniteMeasure U] [IsFiniteMeasure (phaseMeasure Ω μ)]
    (matchLaw : ∀ x ∈ AΩ, euclidSourceKernel μ x = confinedLaw (a x))
    (Q : ∀ t > 0, Integrable (metricDualPair AΩ t (fun x z ↦
      confinedProbabilityDist (a x) (a (x+t • z))^2)) (dualPairMeasure AΩ))
    (data : ∀ c : WeakTest Ω q →₀ ℝ, KineticDualTestData a μ c)
    {I : Type*} {l : Filter I} [l.NeBot] {t : I → ℝ} (tp : ∀ᶠ i in l, 0 < t i)
    (tz : Tendsto t l (𝓝[>] 0)) {E : ℝ} (e0 : 0 ≤ E)
    (en : Tendsto (fun i ↦ lmtvDirApprox AΩ (t i)
      (fun x y ↦ confinedProbabilityDist (a x) (a y)^2)) l (𝓝 E)) :
    dirichletEnergy Ω μ ≤ ENNReal.ofReal E := by
  let κ := euclidSourceKernel μ
  letI : IsMarkovKernel κ := inferInstanceAs
    (IsMarkovKernel (μ.comap (EuclideanSpace.measurableEquiv (Fin d))
      (EuclideanSpace.measurableEquiv (Fin d)).measurable))
  let J (c : WeakTest Ω q →₀ ℝ) (i : I) := metricDualEnergy AΩ a
    (metricLiftTest (euclidJointTest c)) (metricLiftGradient (euclidJointGradient c)) (t i)
  apply kinetic_lower_of_test_bounds e0 (tz.mono_right nhdsWithin_le_nhds) rfl en J (fun c ↦ (data c).T)
  · intro c
    let r := data c
    obtain ⟨S,hS,sub,supp⟩ := euclidJointTest_support c
    have h := kernel_dual_action_limit hd (euclidSourceDomain_open hΩ)
      a κ matchLaw hS sub (euclidJointTest c) (fun i ↦ (euclidJointTest_continuous c i).measurable)
      (euclidJointDerivative c) (euclidJointTest_derivative c) r.bd r.lip supp r.intD
      (euclidJointGradient c) r.ig r.mN r.iN r.iΔ
    rw [euclid_joint_dual_local_eq hΩ.measurableSet c] at h
    exact h.comp tz
  · intro c
    let r := data c
    filter_upwards [tp] with i hi
    have cφ (x z : X) : Continuous (metricLiftTest (euclidJointTest c) x z) := by
      unfold metricLiftTest kernelJointDirectionalTest
      have C : Continuous (fun y : H ↦ (x,(eH).symm y)) :=
        continuous_const.prodMk (EuclideanSpace.equiv (Fin q) ℝ).continuous
      exact continuous_finset_sum _ (fun j _ ↦ continuous_const.mul ((euclidJointTest_continuous c j).comp C))
    have cG (x z : X) : Continuous (metricLiftGradient (euclidJointGradient c) x z) := by
      unfold metricLiftGradient directionSum
      have C : Continuous (fun y : H ↦ (x,(eH).symm y)) :=
        continuous_const.prodMk (EuclideanSpace.equiv (Fin q) ℝ).continuous
      exact continuous_finset_sum _ (fun j _ ↦ continuous_const.smul ((euclidJointGradient_continuous c j).comp C))
    exact metric_dual_weighted_lower hd (euclidSourceDomain_open hΩ).measurableSet hK a
      (metricLiftTest (euclidJointTest c)) (metricLiftGradient (euclidJointGradient c))
      hi cφ cG r.Tay (r.iD _ hi) (Q _ hi)

#print axioms euclid_kinetic_lower_from_dual_data
end
end WassersteinHarmonicMapUniqueness
