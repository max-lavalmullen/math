import MathProofs.WassersteinActualDualTaylor

/-! Uniform finite-measure estimates for the genuine grouped weak tests. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} {Ω : Set (Coord d)} {K : Set (Coord q)}
local notation "X" => SourceEuclidean d
local notation "Y" => Coord q
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "ℒ" => (volume : Measure X)
local notation "AΩ" => euclidSourceDomain Ω
local notation "V" => Measure.restrict ℒ (sourceBall d)
local notation "U" => Measure.restrict ℒ AΩ
local notation "eH" => dualEuclidean q

theorem unitBall_coordinate_abs_le {z : X} (hz : z ∈ sourceBall d) (i : Fin d) :
    |z i| ≤ 1 := by
  have Z : ‖z‖ ≤ (1:ℝ) := by simpa only [sourceBall,Metric.mem_closedBall,dist_zero_right] using hz
  refine (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp ?_
  calc
    _ ≤ ∑ j, ‖z j‖^2 := by
      rw [← Real.norm_eq_abs]
      exact Finset.single_le_sum (f:=fun j ↦ ‖z j‖^2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    _ = ‖z‖^2 := (EuclideanSpace.norm_sq_eq z).symm
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg z) Z 2

theorem derivative_cont_bound_actual (c : WeakTest Ω q →₀ ℝ) :
    (∀ i, Continuous (euclidJointDerivative c i)) ∧
      ∃ R ≥ 0, ∀ i p, ‖euclidJointDerivative c i p‖ ≤ R := by
  classical
  have eq (i) : euclidJointDerivative c i = fderiv ℝ (euclidJointTest c i) :=
    funext (fun p ↦ (euclidJointTest_derivative c i p).fderiv.symm)
  have C (i) : Continuous (euclidJointDerivative c i) := by
    rw [eq]
    exact (euclidJointTest_smooth_compact c i).1.continuous_fderiv (by simp)
  choose R hR using fun i ↦ (C i).bounded_above_of_compact_support (by
    rw [eq]
    exact (euclidJointTest_smooth_compact c i).2.fderiv ℝ)
  refine ⟨C,∑ j, max (R j) 0, Finset.sum_nonneg (fun j _ ↦ le_max_right _ _),?_⟩
  intro i p
  exact (hR i p).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (f:=fun j ↦ max (R j) 0) (fun j _ ↦ le_max_right _ _) (Finset.mem_univ i)))

theorem gradient_uniform_bound_actual (c : WeakTest Ω q →₀ ℝ) :
    ∃ R ≥ 0, ∀ i p, ‖euclidJointGradient c p i‖ ≤ R := by
  obtain ⟨_,r,r0,bd⟩ := derivative_cont_bound_actual c
  refine ⟨Real.sqrt ((q:ℝ)*r^2),Real.sqrt_nonneg _,?_⟩
  intro i p
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity),EuclideanSpace.norm_sq_eq]
  have B (j : Fin q) : ‖(euclidJointGradient c p i) j‖ ≤ r := by
    change ‖euclidJointDerivative c i p (0,Pi.single j 1)‖ ≤ r
    have h := (euclidJointDerivative c i p).le_opNorm (0,Pi.single j 1)
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),Pi.norm_single,norm_one,mul_one] at h
    exact h.trans (bd i p)
  calc
    _ ≤ ∑ j : Fin q, r^2 := Finset.sum_le_sum (fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (B j) 2)
    _ = _ := by simp [nsmul_eq_mul]

theorem finite_dual_test_integrability [IsFiniteMeasure U]
    (μ : Kernel (Coord d) Y) [IsMarkovKernel μ] (c : WeakTest Ω q →₀ ℝ) :
    let κ := euclidSourceKernel μ
    let G := euclidJointGradient c
    let D := euclidJointDerivative c
    Integrable (fun p : X×(X×Y) ↦ ∑ i, p.1 i * D i p.2 (p.1,0))
      ((V).prod ((U).compProd κ)) ∧
    Integrable (fun p : X×(X×Y) ↦ ‖directionSum (G p.2) p.1‖^2)
      ((V).prod ((U).compProd κ)) ∧
    Measurable (fun p : X×X ↦ kernelDualPenalty κ G p.1 p.2) ∧
    Integrable (fun p : X×X ↦ kernelDualPenalty κ G p.1 p.2) (dualPairMeasure AΩ) := by
  classical
  let κ := euclidSourceKernel μ
  let G := euclidJointGradient c
  let D := euclidJointDerivative c
  let η := (U).compProd κ
  letI : IsMarkovKernel κ := inferInstanceAs
    (IsMarkovKernel (μ.comap (EuclideanSpace.measurableEquiv (Fin d))
      (EuclideanSpace.measurableEquiv (Fin d)).measurable))
  letI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact (sourceBall_compact d).measure_lt_top⟩
  letI : IsFiniteMeasure (dualPairMeasure AΩ) := inferInstanceAs (IsFiniteMeasure ((U).prod V))
  have aeB : ∀ᵐ z : X ∂V, z ∈ sourceBall d := ae_restrict_mem (sourceBall_compact d).measurableSet
  have aeF : ∀ᵐ p : X×(X×Y) ∂(V).prod η, p.1 ∈ sourceBall d :=
    (Measure.quasiMeasurePreserving_fst (μ:=V) (ν:=η)).ae aeB
  obtain ⟨cD,r,r0,dr⟩ := derivative_cont_bound_actual c
  obtain ⟨s,s0,gs⟩ := gradient_uniform_bound_actual c
  have n (z : X) (hz : z ∈ sourceBall d) (p : X×Y) :
      ‖directionSum (G p) z‖^2 ≤ ((d:ℝ)*s)^2 := by
    have v : ‖directionSum (G p) z‖ ≤ (d:ℝ)*s := by
      unfold directionSum
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ j : Fin d, s := Finset.sum_le_sum (fun j _ ↦ by
          rw [norm_smul,Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (unitBall_coordinate_abs_le hz j) (norm_nonneg _)).trans
            (by simpa only [one_mul] using gs j p))
        _ = _ := by simp [nsmul_eq_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) v 2
  have cN : Continuous (fun p : X×(X×Y) ↦ ‖directionSum (G p.2) p.1‖^2) := by
    apply Continuous.pow (Continuous.norm ?_)
    exact continuous_finset_sum _ (fun j _ ↦
      ((continuous_source_coord j).comp continuous_fst).smul
        ((euclidJointGradient_continuous c j).comp continuous_snd))
  have nsm : StronglyMeasurable (fun p : (X×X)×Y ↦
      ‖directionSum (G (p.1.1,p.2)) p.1.2‖^2) :=
    (cN.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
       ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
  have mN : Measurable (fun p : X×X ↦ kernelDualPenalty κ G p.1 p.2) :=
    (nsm.integral_kernel_prod_right' (κ := κ.comap (Prod.fst : X×X → X) measurable_fst)).measurable.div_const 2
  refine ⟨?_,?_,mN,?_⟩
  · apply Integrable.of_bound ?_ ((d:ℝ)*r) ?_
    · apply Continuous.aestronglyMeasurable
      exact continuous_finset_sum _ (fun i _ ↦ ((continuous_source_coord i).comp continuous_fst).mul
        (((cD i).comp continuous_snd).clm_apply (continuous_fst.prodMk continuous_const)))
    · filter_upwards [aeF] with p hp
      have hz : ‖p.1‖ ≤ 1 := by
        simpa only [sourceBall,Metric.mem_closedBall,dist_zero_right] using hp
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ i : Fin d, r := Finset.sum_le_sum (fun i _ ↦ by
          rw [norm_mul,Real.norm_eq_abs]
          refine (mul_le_mul_of_nonneg_right (unitBall_coordinate_abs_le hp i) (norm_nonneg _)).trans ?_
          rw [one_mul]
          exact ((D i p.2).le_opNorm _).trans (by
            rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
            exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans (by simpa only [mul_one] using dr i p.2)))
        _ = _ := by simp [nsmul_eq_mul]
  · exact Integrable.of_bound cN.aestronglyMeasurable _ (aeF.mono fun p hp ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact n p.1 hp p.2)
  · apply Integrable.of_bound mN.aestronglyMeasurable (((d:ℝ)*s)^2/2)
    have aeS : ∀ᵐ p : X×X ∂dualPairMeasure AΩ, p.2 ∈ sourceBall d :=
      (Measure.quasiMeasurePreserving_snd (μ:=U) (ν:=V)).ae aeB
    filter_upwards [aeS] with p hp
    have b := norm_integral_le_of_norm_le_const (μ:=κ p.1)
      (f:=fun y : Y ↦ ‖directionSum (G (p.1,y)) p.2‖^2) (C:=((d:ℝ)*s)^2)
      (ae_of_all _ (fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact n p.2 hp (p.1,y)))
    have b' : ‖∫ y, ‖directionSum (G (p.1,y)) p.2‖^2 ∂κ p.1‖ ≤ ((d:ℝ)*s)^2 := by
      simpa [measureReal_def] using b
    rw [kernelDualPenalty,norm_div,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact div_le_div_of_nonneg_right b' (by norm_num)

#print axioms derivative_cont_bound_actual
#print axioms gradient_uniform_bound_actual
#print axioms finite_dual_test_integrability
end
end WassersteinHarmonicMapUniqueness
