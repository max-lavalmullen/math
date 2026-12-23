import MathProofs.WassersteinPhaseVariableObservable
import MathProofs.WassersteinDistanceCollarWeakExtension

/-! The converse phase boundary identity reduces to normalized collar
energy of one scalar moment for each original phase test. No
separated-test density in a derivative norm is needed. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric ContinuousLinearMap
open scoped ENNReal ContDiff Topology BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1650000
variable {d q : ℕ} {U : Set (Coord d)}
local notation "P" => Phase d q
local notation "X" => Coord d
local notation "Y" => Coord q

private theorem weak_test_integrals_restrict {f h : X → ℝ} {e : X} {ψ : X → ℝ}
    (sub : tsupport ψ ⊆ U) :
    (∫ x in U, f x*fderiv ℝ ψ x e) = (∫ x, f x*fderiv ℝ ψ x e) ∧
    (∫ x in U, h x*ψ x) = (∫ x, h x*ψ x) := by
  constructor
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    change f x * fderiv ℝ ψ x e = 0
    rw [fderiv_of_notMem_tsupport ℝ (fun p ↦ hx (sub p)),ContinuousLinearMap.zero_apply,mul_zero]
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    change h x*ψ x = 0
    rw [image_eq_zero_of_notMem_tsupport (fun p ↦ hx (sub p)),mul_zero]

theorem finite_action_variableObservable_difference_local_weak
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    (hU : volume U < ⊤) {v w : Fin d → P → Y}
    (hv : AdmissibleVelocity U κ v) (hw : AdmissibleVelocity U η w)
    (i : Fin d) {A : P → ℝ} (as : ContDiff ℝ ∞ A) (ac : HasCompactSupport A) :
    weakDirectionalDerivative volume U (Pi.single i 1)
      (phaseVariableMoment κ A - phaseVariableMoment η A)
      (phaseVariableDerivative κ v i A - phaseVariableDerivative η w i A) := by
  let f := phaseVariableMoment κ A
  let g := phaseVariableMoment η A
  let F := phaseVariableDerivative κ v i A
  let G := phaseVariableDerivative η w i A
  let e : X := Pi.single i 1
  have a1 : ContDiff ℝ 1 A := as.of_le (by simp)
  have mf : MemLp f 2 (volume.restrict U) := phase_variableMoment_memLp hU as.continuous ac
  have mg : MemLp g 2 (volume.restrict U) := phase_variableMoment_memLp hU as.continuous ac
  have mF : MemLp F 2 (volume.restrict U) := phase_variableDerivative_memLp hU hv i a1 ac
  have mG : MemLp G 2 (volume.restrict U) := phase_variableDerivative_memLp hU hw i a1 ac
  have wf : weakDirectionalDerivative volume U e f F :=
    finite_action_variableObservable_local_weak hU hv i as ac
  have wg : weakDirectionalDerivative volume U e g G :=
    finite_action_variableObservable_local_weak hU hw i as ac
  have zd : weakDirectionalDerivative volume U e (f-g) (F-G) := by
    intro ψ ps pc pu
    let Pψ (x : X) := fderiv ℝ ψ x e
    have pd : Continuous Pψ := (ps.continuous_fderiv (by simp)).clm_apply continuous_const
    have qd : HasCompactSupport Pψ := pc.fderiv_apply ℝ e
    have mψ : MemLp ψ 2 (volume.restrict U) :=
      (show MemLp ψ 2 volume from ps.continuous.memLp_of_hasCompactSupport pc).mono_measure
        Measure.restrict_le_self
    have md : MemLp Pψ 2 (volume.restrict U) :=
      (show MemLp Pψ 2 volume from pd.memLp_of_hasCompactSupport qd).mono_measure
        Measure.restrict_le_self
    have H := wf ψ ps pc pu
    have I := wg ψ ps pc pu
    obtain ⟨l1,r1⟩ := weak_test_integrals_restrict (f:=f) (h:=F) (e:=e) pu
    obtain ⟨l2,r2⟩ := weak_test_integrals_restrict (f:=g) (h:=G) (e:=e) pu
    obtain ⟨l3,r3⟩ := weak_test_integrals_restrict (f:=f-g) (h:=F-G) (e:=e) pu
    rw [← l1,← r1] at H
    rw [← l2,← r2] at I
    rw [← l3,← r3]
    change (∫ x in U, f x*Pψ x) = -(∫ x in U,F x*ψ x) at H
    change (∫ x in U, g x*Pψ x) = -(∫ x in U,G x*ψ x) at I
    change (∫ x in U, (f x-g x)*Pψ x) = -(∫ x in U,(F x-G x)*ψ x)
    simp only [sub_mul]
    have If : Integrable (fun x ↦ f x*Pψ x) (volume.restrict U) := mf.integrable_mul md
    have Ig : Integrable (fun x ↦ g x*Pψ x) (volume.restrict U) := mg.integrable_mul md
    have IF : Integrable (fun x ↦ F x*ψ x) (volume.restrict U) := mF.integrable_mul mψ
    have IG : Integrable (fun x ↦ G x*ψ x) (volume.restrict U) := mG.integrable_mul mψ
    rw [integral_sub If Ig,integral_sub IF IG]
    linarith only [H,I]
  exact zd

theorem variable_phase_boundary_eq_of_metric_collar
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    (oU : IsOpen U) (bU : Bornology.IsBounded U) (nU : Uᶜ.Nonempty)
    {v w : Fin d → P → Y} (hv : AdmissibleVelocity U κ v) (hw : AdmissibleVelocity U η w)
    (i : Fin d) {A : P → ℝ} (as : ContDiff ℝ ∞ A) (ac : HasCompactSupport A)
    (δ : ℕ → ℝ) (dp : ∀ n, 0 < δ n) (dL : Tendsto δ atTop (𝓝 0))
    (energy : Tendsto (fun n ↦ (∫ x in U ∩ {x | infDist x Uᶜ ≤ 4*δ n},
      (phaseVariableMoment κ A x - phaseVariableMoment η A x)^2) / (δ n)^2)
      atTop (𝓝 0)) :
    phaseBoundaryFunctional U κ v i A = phaseBoundaryFunctional U η w i A := by
  have hU := bU.measure_lt_top (μ:=volume)
  haveI : IsFiniteMeasure ((volume : Measure X).restrict U) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  let f := phaseVariableMoment κ A
  let g := phaseVariableMoment η A
  let F := phaseVariableDerivative κ v i A
  let G := phaseVariableDerivative η w i A
  let e : X := Pi.single i 1
  have a1 : ContDiff ℝ 1 A := as.of_le (by simp)
  have mf : MemLp f 2 (volume.restrict U) := phase_variableMoment_memLp hU as.continuous ac
  have mg : MemLp g 2 (volume.restrict U) := phase_variableMoment_memLp hU as.continuous ac
  have mF : MemLp F 2 (volume.restrict U) := phase_variableDerivative_memLp hU hv i a1 ac
  have mG : MemLp G 2 (volume.restrict U) := phase_variableDerivative_memLp hU hw i a1 ac
  have wf : weakDirectionalDerivative volume U e f F :=
    finite_action_variableObservable_local_weak hU hv i as ac
  have wg : weakDirectionalDerivative volume U e g G :=
    finite_action_variableObservable_local_weak hU hw i as ac
  have zd : weakDirectionalDerivative volume U e (f-g) (F-G) :=
    finite_action_variableObservable_difference_local_weak hU hv hw i as ac
  have GW := weakDirectionalDerivative_zero_extend_of_metric_collar oU bU nU
    (mf.sub mg) (mF.sub mG) zd δ dp dL energy
  obtain ⟨χ,cs,cc,ch⟩ := compact_target_cutoff_one (bU.isCompact_closure)
  have c1 (x : X) (hx : x ∈ U) : χ x = 1 := (ch x (subset_closure hx)).eq_of_nhds
  have cd (x : X) (hx : x ∈ U) : fderiv ℝ χ x = 0 := by
    rw [(ch x (subset_closure hx)).fderiv_eq]
    exact congrFun (fderiv_fun_const (𝕜:=ℝ) (E:=X) (1:ℝ)) x
  have J := GW χ cs cc (subset_univ _)
  have zero : (∫ x, U.indicator (f-g) x * fderiv ℝ χ x e) = 0 := by
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun x ↦ ?_
    change U.indicator (f-g) x * fderiv ℝ χ x e = 0
    by_cases hx : x ∈ U
    · rw [cd x hx,ContinuousLinearMap.zero_apply,mul_zero]
    · rw [indicator_of_notMem hx,zero_mul]
  have EE : (∫ x, U.indicator (F-G) x * χ x) = ∫ x in U, (F-G) x := by
    rw [← integral_indicator oU.measurableSet]
    apply integral_congr_ae
    refine Eventually.of_forall fun x ↦ ?_
    change U.indicator (F-G) x * χ x = U.indicator (F-G) x
    by_cases hx : x ∈ U
    · rw [c1 x hx,mul_one]
    · rw [indicator_of_notMem hx,zero_mul]
  change (∫ x, U.indicator (f-g) x * fderiv ℝ χ x e) =
    -(∫ x, U.indicator (F-G) x * χ x) at J
  rw [zero,EE] at J
  have L : (∫ x in U,F x-G x) = 0 := by
    change 0 = -(∫ x in U,F x-G x) at J
    linarith only [J]
  rw [integral_sub (mF.integrable (by norm_num)) (mG.integrable (by norm_num)),sub_eq_zero] at L
  rw [phase_boundaryFunctional_eq_integral_variableDerivative hU hv i a1 ac,
    phase_boundaryFunctional_eq_integral_variableDerivative hU hw i a1 ac]
  exact L

theorem phase_sameBoundaryFunctional_of_variable_metric_collar
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    (oU : IsOpen U) (bU : Bornology.IsBounded U) (nU : Uᶜ.Nonempty)
    {v w : Fin d → P → Y} (hv : AdmissibleVelocity U κ v) (hw : AdmissibleVelocity U η w)
    (δ : ℕ → ℝ) (dp : ∀ n, 0 < δ n) (dL : Tendsto δ atTop (𝓝 0))
    (energy : ∀ A : P → ℝ, ContDiff ℝ ∞ A → HasCompactSupport A →
      Tendsto (fun n ↦ (∫ x in U ∩ {x | infDist x Uᶜ ≤ 4*δ n},
        (phaseVariableMoment κ A x - phaseVariableMoment η A x)^2) / (δ n)^2)
        atTop (𝓝 0)) :
    PhaseSameBoundaryFunctional U κ η v w := by
  intro i A as ac
  exact variable_phase_boundary_eq_of_metric_collar oU bU nU hv hw i as ac δ dp dL (energy A as ac)

#print axioms finite_action_variableObservable_difference_local_weak
#print axioms variable_phase_boundary_eq_of_metric_collar
#print axioms phase_sameBoundaryFunctional_of_variable_metric_collar
end
end WassersteinHarmonicMapUniqueness
