import MathProofs.WassersteinDiskRMSWeak
import MathProofs.WassersteinSingularDiskExactAction
import MathProofs.WassersteinDiskScalarMinimum
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! The two actual singular disk laws attain the minimum against all
kinetic competitors with the same almost-everywhere inward endpoint. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology BigOperators InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 450000
local notation "E" => SourceEuclidean 2
local notation "Ω" => (Metric.ball (0:E) 1)
local notation "X" => (Fin 1 → ℝ)
local notation "ℒ" => (volume : Measure E)
local notation "ρ" => (Measure.restrict ℒ Ω)
local notation "T" => diskCoordinatesToEuclidean
local notation "D" => (T ⁻¹' Ω)

def SingularDiskScalarPair.component (p : SingularDiskScalarPair) (j : Fin 2) : E → ℝ :=
  if j = 0 then p.u else p.v

theorem SingularDiskScalarPair.law_rms (p : SingularDiskScalarPair) (x : E) (j : Fin 2) :
    coordinateRMS (p.law false x) j = p.component j x := by
  unfold SingularDiskScalarPair.law
  rw [coordinateRMS_antipodalLaw]
  fin_cases j <;> simp [SingularDiskScalarPair.component,signedAtom,
    abs_of_nonneg (p.bounded x).1.1,abs_of_nonneg (p.bounded x).2.1]

def DiskKineticEndpoint (p : SingularDiskScalarPair) (κ : Kernel (Coord 2) (Coord 2)) : Prop :=
  ∀ k : Fin 2 × Bool, ∀ᵐ x ∂(volume : Measure X).restrict diskCollarBase,
    ∃ F : ℝ → Measure (Coord 2),
      (∀ t, IsProbabilityMeasure (F t)) ∧ (∀ t, F t unitTargetSquareᶜ = 0) ∧
      F =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 (1/4:ℝ))]
        (fun t ↦ κ ((T).symm (diskCollarInward k (x,t)))) ∧
      Tendsto (fun t ↦ wassersteinSquared (F t) (p.law false (diskCollarInward k (x,0))))
        (𝓝[Ioc 0 (1/4:ℝ)] 0) (𝓝 0)

theorem DiskKineticEndpoint.rms (p : SingularDiskScalarPair)
    {κ : Kernel (Coord 2) (Coord 2)} (h : DiskKineticEndpoint p κ) (j : Fin 2)
    (k : Fin 2 × Bool) : ∀ᵐ x ∂(volume : Measure X).restrict diskCollarBase,
      ∃ v : ℝ → ℝ, v =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 (1/4:ℝ))]
        (fun t ↦ coordinateRMS (κ ((T).symm (diskCollarInward k (x,t)))) j) ∧
      Tendsto v (𝓝[Ioc 0 (1/4:ℝ)] 0) (𝓝 (p.component j (diskCollarInward k (x,0)))) := by
  filter_upwards [h k] with x ⟨F,fp,fs,fe,ft⟩
  haveI (t : ℝ) : IsProbabilityMeasure (F t) := fp t
  refine ⟨fun t ↦ coordinateRMS (F t) j,fe.mono (fun t eq ↦ congrArg (fun m ↦ coordinateRMS m j) eq),?_⟩
  rw [← p.law_rms]
  apply coordinateRMS_preserves_trace_limit
    (fun t i ↦ compact_support_coordinate_memLp (F t) (show IsCompact unitTargetSquare from isCompact_Icc) (fs t) i)
    _ ft
  intro i
  exact antipodalLaw_coord_memLp _ i

theorem unit_square_coordinateRMS_memLp (κ : Kernel (Coord 2) (Coord 2)) [IsMarkovKernel κ]
    (sκ : ∀ x, κ x unitTargetSquareᶜ = 0) (j : Fin 2) :
    MemLp (fun x ↦ coordinateRMS (κ ((T).symm x)) j) 2 ρ := by
  haveI : IsFiniteMeasure ρ := ⟨by rw [Measure.restrict_apply_univ]; exact
    (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall (0:E) 1).measure_lt_top⟩
  have M : Measurable (fun x ↦ coordinateRMS (κ x) j) :=
    (StronglyMeasurable.integral_kernel_prod_right (κ:=κ)
      (f:=fun (_ : Coord 2) y ↦ (y j)^2)
      ((measurable_pi_apply j).comp measurable_snd |>.pow_const 2).stronglyMeasurable).measurable.sqrt
  apply MemLp.of_bound (M.comp (T).symm.continuous.measurable).aestronglyMeasurable 1
  refine Eventually.of_forall fun x ↦ ?_
  let μ := κ ((T).symm x)
  have H : ∀ᵐ y ∂μ, y ∈ unitTargetSquare := by
    rw [ae_iff]
    exact sκ ((T).symm x)
  have I := (compact_support_coordinate_memLp μ (show IsCompact unitTargetSquare from isCompact_Icc)
    (sκ ((T).symm x)) j).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have B : (∫ y, (y j)^2 ∂μ) ≤ 1 := by
    have Q := integral_mono_ae (show Integrable (fun y ↦ (y j)^2) μ by
      simpa [Real.norm_eq_abs,sq_abs] using I) (integrable_const (1:ℝ))
      (H.mono fun y h ↦ by
        have B₀ : (-1:ℝ) ≤ y j := h.1 j
        have B₁ : y j ≤ 1 := h.2 j
        nlinarith [mul_nonneg (sub_nonneg.mpr B₀) (sub_nonneg.mpr B₁)])
    simpa using Q
  change ‖Real.sqrt (∫ y, (y j)^2 ∂μ)‖ ≤ 1
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt B).trans_eq Real.sqrt_one

def DiskProjectedEndpoint (p : SingularDiskScalarPair) (κ : Kernel (Coord 2) (Coord 2)) (j : Fin 2) : Prop :=
  ∀ k : Fin 2 × Bool, ∀ᵐ x ∂(volume : Measure X).restrict diskCollarBase,
    ∃ v : ℝ → ℝ, v =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 (1/4:ℝ))]
      (fun t ↦ coordinateRMS (κ ((T).symm (diskCollarInward k (x,t)))) j) ∧
      Tendsto v (𝓝[Ioc 0 (1/4:ℝ)] 0) (𝓝 (p.component j (diskCollarInward k (x,0))))

def DiskProjectedEndpointCriterion (p : SingularDiskScalarPair) (κ : Kernel (Coord 2) (Coord 2)) : Prop :=
  ∀ j : Fin 2, ∀ G : E → E, MemLp G 2 ρ →
    (∀ z, weakDirectionalDerivative ℒ Ω z (fun x ↦ coordinateRMS (κ ((T).symm x)) j)
      (directionGrad G z)) → DiskProjectedEndpoint p κ j

theorem SingularDiskScalarPair.kinetic_ge_of_projected_endpoint_criterion (p : SingularDiskScalarPair)
    (κ : Kernel (Coord 2) (Coord 2)) [IsMarkovKernel κ]
    (cs : ∀ x, κ x unitTargetSquareᶜ = 0) (tr : DiskProjectedEndpointCriterion p κ) :
    ∀ neg : Bool, dirichletEnergy D (antipodalKernel (p.coordAtom neg) (p.coordAtom_measurable neg)) ≤
      dirichletEnergy D κ := by
  intro neg
  rw [p.kinetic_dirichlet_exact neg]
  unfold dirichletEnergy
  apply le_iInf
  rintro ⟨v,hv⟩
  let v' (i : Fin 2) := (hv.1 i).mk (v i)
  have m (i : Fin 2) : Measurable (v' i) := (hv.1 i).stronglyMeasurable_mk.measurable
  have ae : ∀ᵐ y ∂phaseMeasure D κ, ∀ i, v i y = v' i y := ae_all_iff.mpr fun i ↦ (hv.1 i).ae_eq_mk
  have oD : IsOpen D := Metric.isOpen_ball.preimage (T).continuous
  have fin : (volume : Measure (Coord 2)) D < ⊤ := by
    have h := congrArg (fun ν : Measure E ↦ ν univ) disk_coordinate_restrict_measurePreserving.map_eq
    change Measure.map T ((volume : Measure (Coord 2)).restrict D) univ = ρ univ at h
    rw [Measure.map_apply (T).continuous.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ,Measure.restrict_apply_univ] at h
    exact h.trans_lt ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0:E) 1).measure_lt_top)
  obtain ⟨W,I,Q⟩ := kinetic_coordinateRMS_full_projected_energy oD fin
    (admissibleVelocity_congr hv ae) m (show IsCompact unitTargetSquare from isCompact_Icc) cs
  let G := rmsKineticGradient κ v'
  let F (j : Fin 2) := diskRMSWeakGradient (fun i ↦ G i j)
  have mp := MeasurePreserving.symm (T).toHomeomorph.toMeasurableEquiv disk_coordinate_restrict_measurePreserving
  have mg (i j : Fin 2) : MemLp (G i j ∘ (T).symm) 2 ρ :=
    ((memLp_two_iff_integrable_sq (rmsKineticGradient_measurable κ m i j).aestronglyMeasurable).mpr
      (I i j)).comp_measurePreserving mp
  have mF (j : Fin 2) : MemLp (F j) 2 ρ := by
    apply memLp_piLp_iff.mpr
    intro i
    exact mg i j
  let f (j : Fin 2) (x : E) := coordinateRMS (κ ((T).symm x)) j
  have mf (j : Fin 2) := unit_square_coordinateRMS_memLp κ cs j
  haveI : IsFiniteMeasure ρ := ⟨by rw [Measure.restrict_apply_univ]; exact
    (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall (0:E) 1).measure_lt_top⟩
  have mU (j : Fin 2) : MemLp (p.component j) 2 ρ := by
    apply MemLp.of_bound
      (show AEStronglyMeasurable (p.component j) ρ by
        fin_cases j
        · simpa [SingularDiskScalarPair.component] using (p.ru.aestronglyMeasurable : AEStronglyMeasurable p.u ρ)
        · simpa [SingularDiskScalarPair.component] using (p.rv.aestronglyMeasurable : AEStronglyMeasurable p.v ρ)) 1
    refine Eventually.of_forall fun x ↦ ?_
    fin_cases j <;> simp [SingularDiskScalarPair.component,Real.norm_of_nonneg (p.bounded x).1.1,
      Real.norm_of_nonneg (p.bounded x).2.1,(p.bounded x).1.2,(p.bounded x).2.2]
  have sp (j : Fin 2) : ContDiffOn ℝ 1 (p.component j) Ω := by
    fin_cases j
    · intro x hx
      simpa [SingularDiskScalarPair.component] using ((p.hu x hx).1.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffWithinAt
    · intro x hx
      simpa [SingularDiskScalarPair.component] using ((p.hv x hx).1.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffWithinAt
  have muG (j : Fin 2) : MemLp (gradient (p.component j)) 2 ρ := by
    fin_cases j
    · simpa [SingularDiskScalarPair.component] using p.gu
    · simpa [SingularDiskScalarPair.component] using p.gv
  have cc (j : Fin 2) : ContinuousOn (p.component j) (Metric.closedBall (0:E) 1) := by
    fin_cases j
    · simpa [SingularDiskScalarPair.component] using p.cu
    · simpa [SingularDiskScalarPair.component] using p.cv
  have orth (j : Fin 2) (b : zeroDirichletGraph Ω) :
      (∫ x in Ω, inner ℝ (gradient (p.component j) x) (b.val.2 x)) = 0 := by
    fin_cases j
    · simpa [SingularDiskScalarPair.component] using p.uorth b
    · simpa [SingularDiskScalarPair.component] using p.vorth b
  have P (j : Fin 2) :
      (∫ x in Ω, ‖gradient (p.component j) x‖^2) ≤ ∫ x in Ω, ‖F j x‖^2 := by
    have mw : ∀ z, weakDirectionalDerivative ℒ Ω z (f j) (directionGrad (F j) z) :=
      diskWeak_assemble (f:=fun x ↦ coordinateRMS (κ x) j) (G:=fun i ↦ G i j)
        (mf j) (fun i ↦ mg i j) (fun i ↦ W i j)
    have h := disk_scalar_dirichlet_defect (w:=f j) (u:=p.component j) (G:=F j)
      (mf j) (mU j) (mF j) (muG j)
      (sp j) (cc j) mw (orth j) (tr j (F j) (mF j) mw)
    rw [h]
    exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)
  have eq (j : Fin 2) : (∫ x in Ω, ‖F j x‖^2) = ∑ i : Fin 2, ∫ x in D,(G i j x)^2 := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    have row (i : Fin 2) (x : E) : ‖F j x i‖^2 = (G i j ((T).symm x))^2 := by
      change ‖G i j ((T).symm x)‖^2 = _
      rw [Real.norm_eq_abs,sq_abs]
    simp_rw [row]
    rw [integral_finset_sum _ (fun i _ ↦ by
      simpa [Function.comp_apply,Real.norm_eq_abs,sq_abs] using (mg i j).integrable_norm_pow (by decide : (2:ℕ) ≠ 0))]
    apply Finset.sum_congr rfl
    intro i _
    exact mp.integral_comp (T).symm.toHomeomorph.measurableEmbedding (fun x ↦ (G i j x)^2)
  have IU := p.gu.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have IV := p.gv.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have IUV : Integrable (fun x ↦ ‖gradient p.u x‖^2 + ‖gradient p.v x‖^2) ρ := IU.add IV
  rw [← ofReal_integral_eq_lintegral_ofReal IUV (ae_of_all _ (fun _ ↦ by positivity))]
  have hf : ENNReal.ofReal (1/2:ℝ) = 1/2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [← hf,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),integral_add IU IV]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))).trans
    (Q.trans_eq (kineticAction_congr_fields ae).symm)
  rw [Finset.sum_comm,Fin.sum_univ_two,← eq 0,← eq 1]
  exact add_le_add (by simpa [SingularDiskScalarPair.component] using P 0)
    (by simpa [SingularDiskScalarPair.component] using P 1)

theorem SingularDiskScalarPair.kinetic_ge_of_endpoints (p : SingularDiskScalarPair)
    (κ : Kernel (Coord 2) (Coord 2)) [IsMarkovKernel κ]
    (cs : ∀ x, κ x unitTargetSquareᶜ = 0) (tr : DiskKineticEndpoint p κ) :
    ∀ neg : Bool, dirichletEnergy D (antipodalKernel (p.coordAtom neg) (p.coordAtom_measurable neg)) ≤
      dirichletEnergy D κ :=
  p.kinetic_ge_of_projected_endpoint_criterion κ cs (fun j _ _ _ k ↦ DiskKineticEndpoint.rms p tr j k)

theorem SingularDiskScalarPair.law_square_support (p : SingularDiskScalarPair) (neg : Bool) (y : E) :
    p.law neg y unitTargetSquareᶜ = 0 := by
  have B := signedAtom_in_unitSquare
    (show |p.u y| ≤ 1 by simpa [abs_of_nonneg (p.bounded y).1.1] using (p.bounded y).1.2)
    (show |if neg then -p.v y else p.v y| ≤ 1 by
      cases neg <;> simp [abs_neg,abs_of_nonneg (p.bounded y).2.1,(p.bounded y).2.2])
  exact (antipodalLaw_supported isClosed_Icc.measurableSet B.1 B.2).2

theorem SingularDiskScalarPair.law_kinetic_endpoint (p : SingularDiskScalarPair) (neg : Bool) :
    DiskKineticEndpoint p (antipodalKernel (p.coordAtom neg) (p.coordAtom_measurable neg)) := by
  intro k
  filter_upwards [ae_restrict_mem (μ:=volume) diskCollarBase_measurable] with x hx
  refine ⟨fun t ↦ p.law neg (diskCollarInward k (x,t)),fun t ↦ antipodalLaw_probability _,
    fun _ ↦ p.law_square_support neg _,?_,?_⟩
  · exact Eventually.of_forall fun t ↦ by
      change p.law neg (diskCollarInward k (x,t)) =
        antipodalKernel (p.coordAtom neg) (p.coordAtom_measurable neg) ((T).symm (diskCollarInward k (x,t)))
      rw [antipodalKernel_apply]
      simp only [SingularDiskScalarPair.law,SingularDiskScalarPair.coordAtom,ContinuousLinearEquiv.apply_symm_apply]
  · exact (p.trace_limit neg (diskCollarInward_endpoint_frontier k hx)).comp
      (diskCollarInward_tendsto_closed k hx)

theorem SingularDiskScalarPair.two_kinetic_disk_minimizers (p : SingularDiskScalarPair) :
    let L (neg : Bool) := antipodalKernel (p.coordAtom neg) (p.coordAtom_measurable neg)
    (∀ neg, (∀ x, L neg x unitTargetSquareᶜ = 0) ∧ DiskKineticEndpoint p (L neg) ∧
      ∀ (κ : Kernel (Coord 2) (Coord 2)) [IsMarkovKernel κ],
        (∀ x, κ x unitTargetSquareᶜ = 0) → DiskKineticEndpoint p κ →
        dirichletEnergy D (L neg) ≤ dirichletEnergy D κ) ∧
    (∀ x ∈ D, L false x ≠ L true x) := by
  intro L
  refine ⟨fun neg ↦ ⟨?_, p.law_kinetic_endpoint neg,fun κ _ cs tr ↦
    p.kinetic_ge_of_endpoints κ cs tr neg⟩,?_⟩
  · intro x
    change antipodalKernel (p.coordAtom neg) (p.coordAtom_measurable neg) x unitTargetSquareᶜ = 0
    rw [antipodalKernel_apply]
    exact p.law_square_support neg (T x)
  · intro x hx
    change antipodalKernel (p.coordAtom false) (p.coordAtom_measurable false) x ≠
      antipodalKernel (p.coordAtom true) (p.coordAtom_measurable true) x
    rw [antipodalKernel_apply, antipodalKernel_apply]
    exact p.distinct_interior hx

#print axioms SingularDiskScalarPair.law_rms
#print axioms DiskKineticEndpoint.rms
#print axioms unit_square_coordinateRMS_memLp
#print axioms SingularDiskScalarPair.kinetic_ge_of_projected_endpoint_criterion
#print axioms SingularDiskScalarPair.kinetic_ge_of_endpoints
#print axioms SingularDiskScalarPair.law_kinetic_endpoint
#print axioms SingularDiskScalarPair.two_kinetic_disk_minimizers
end
end WassersteinHarmonicMapUniqueness
