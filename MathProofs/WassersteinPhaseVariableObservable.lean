import MathProofs.WassersteinPhaseTensorBoundary
import MathProofs.WassersteinPhaseFiberL2

/-! Scalarization of an arbitrary source-dependent phase test. Its source
weak derivative is exactly the full phase boundary integrand averaged in
the target, not just the transport term. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1500000
variable {d q : ℕ} {U : Set (Coord d)}
local notation "P" => Phase d q
local notation "X" => Coord d
local notation "Y" => Coord q

def phaseVariableMoment (κ : Kernel X Y) (A : P → ℝ) (x : X) : ℝ :=
  ∫ y, A (x,y) ∂κ x

def phaseVariableDerivative (κ : Kernel X Y) (v : Fin d → P → Y)
    (i : Fin d) (A : P → ℝ) (x : X) : ℝ :=
  ∫ y, fderiv ℝ A (x,y) (Pi.single i 1,v i (x,y)) ∂κ x

private theorem phase_variable_test_memLp {κ : Kernel X Y} [IsMarkovKernel κ]
    (hU : volume U < ⊤) {A : P → ℝ} (as : Continuous A) (ac : HasCompactSupport A) :
    MemLp A 2 (phaseMeasure U κ) := by
  haveI := phaseFinite U κ hU
  obtain ⟨R,hR⟩ := as.bounded_above_of_compact_support ac
  exact MemLp.of_bound as.aestronglyMeasurable R (Eventually.of_forall hR)

private theorem phase_variable_direction_memLp {κ : Kernel X Y} [IsMarkovKernel κ]
    (hU : volume U < ⊤) {v : Fin d → P → Y} (hv : AdmissibleVelocity U κ v)
    (i : Fin d) {A : P → ℝ} (as : ContDiff ℝ 1 A) (ac : HasCompactSupport A) :
    MemLp (fun p ↦ fderiv ℝ A p (Pi.single i 1,v i p)) 2 (phaseMeasure U κ) := by
  haveI := phaseFinite U κ hU
  let e : X := Pi.single i 1
  have v₂ : MemLp (v i) 2 (phaseMeasure U κ) :=
    memLp_pi_iff.mpr (admissible_coordinate_memLp hv i)
  have cd := as.continuous_fderiv le_rfl
  obtain ⟨M,hM⟩ := cd.bounded_above_of_compact_support (ac.fderiv ℝ)
  let R := max M 0
  have r₀ : 0 ≤ R := le_max_right _ _
  have C : MemLp (fun _ : P ↦ R*‖e‖) 2 (phaseMeasure U κ) := memLp_const _
  refine (C.add (v₂.norm.const_mul R)).mono' ?_ ?_
  · exact (continuous_fst.clm_apply continuous_snd :
      Continuous (fun z : (P →L[ℝ] ℝ) × P ↦ z.1 z.2)).measurable.comp_aemeasurable
        (cd.measurable.aemeasurable.prodMk (aemeasurable_const.prodMk (hv.1 i).aemeasurable))
      |>.aestronglyMeasurable
  · refine Eventually.of_forall fun p ↦ ?_
    have ss : ‖(e,v i p)‖ ≤ ‖e‖+‖v i p‖ := by
      rw [Prod.norm_def]
      exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
    calc
      ‖fderiv ℝ A p (e,v i p)‖ ≤ ‖fderiv ℝ A p‖ * ‖(e,v i p)‖ := (fderiv ℝ A p).le_opNorm _
      _ ≤ R * ‖(e,v i p)‖ := mul_le_mul_of_nonneg_right ((hM p).trans (le_max_left _ _)) (norm_nonneg _)
      _ ≤ R*‖e‖+R*‖v i p‖ := by simpa only [mul_add] using mul_le_mul_of_nonneg_left ss r₀

theorem phase_variableMoment_memLp {κ : Kernel X Y} [IsMarkovKernel κ]
    (hU : volume U < ⊤) {A : P → ℝ} (as : Continuous A) (ac : HasCompactSupport A) :
    MemLp (phaseVariableMoment κ A) 2 (volume.restrict U) := by
  haveI := phaseFinite U κ hU
  exact integral_fiber_memLp_two (U:=U) (κ:=κ) (F:=A) (phase_variable_test_memLp hU as ac)

theorem phase_variableDerivative_memLp {κ : Kernel X Y} [IsMarkovKernel κ]
    (hU : volume U < ⊤) {v : Fin d → P → Y} (hv : AdmissibleVelocity U κ v)
    (i : Fin d) {A : P → ℝ} (as : ContDiff ℝ 1 A) (ac : HasCompactSupport A) :
    MemLp (phaseVariableDerivative κ v i A) 2 (volume.restrict U) := by
  haveI := phaseFinite U κ hU
  exact integral_fiber_memLp_two (U:=U) (κ:=κ)
    (F:=fun p : P ↦ fderiv ℝ A p (Pi.single i 1,v i p))
    (phase_variable_direction_memLp hU hv i as ac)

theorem phase_boundaryFunctional_eq_integral_variableDerivative {κ : Kernel X Y} [IsMarkovKernel κ]
    (hU : volume U < ⊤) {v : Fin d → P → Y} (hv : AdmissibleVelocity U κ v)
    (i : Fin d) {A : P → ℝ} (as : ContDiff ℝ 1 A) (ac : HasCompactSupport A) :
    phaseBoundaryFunctional U κ v i A = ∫ x in U, phaseVariableDerivative κ v i A x := by
  have J := phase_boundary_c1_integrable hU hv i as ac
  unfold phaseBoundaryFunctional phaseVariableDerivative phaseMeasure
  exact Measure.integral_compProd J

theorem finite_action_variableObservable_local_weak {κ : Kernel X Y} [IsMarkovKernel κ]
    (hU : volume U < ⊤) {v : Fin d → P → Y} (hv : AdmissibleVelocity U κ v)
    (i : Fin d) {A : P → ℝ} (as : ContDiff ℝ ∞ A) (ac : HasCompactSupport A) :
    weakDirectionalDerivative volume U (Pi.single i 1)
      (phaseVariableMoment κ A) (phaseVariableDerivative κ v i A) := by
  haveI := phaseFinite U κ hU
  intro ψ ps pc pu
  let e : X := Pi.single i 1
  let dψ (x : X) := fderiv ℝ ψ x e
  let H (p : P) := fderiv ℝ A p (e,v i p)
  let B (p : P) := ψ p.1 * A p
  have bs : ContDiff ℝ ∞ B := (ps.comp contDiff_fst).mul as
  have bc : HasCompactSupport B := ac.mul_left
  have bU : tsupport B ⊆ U ×ˢ (univ : Set Y) := by
    let L : Set P := Prod.fst ⁻¹' tsupport ψ
    have lc : IsClosed L := (isClosed_tsupport ψ).preimage continuous_fst
    refine (closure_minimal (s:=Function.support B) (t:=L) ?_ lc).trans ?_
    · intro p hp
      exact subset_closure (left_ne_zero_of_mul hp)
    · intro p hp
      exact ⟨pu hp,mem_univ _⟩
  have L : ∫ p, fderiv ℝ B p (e,v i p) ∂phaseMeasure U κ = 0 := by
    have t := hv.2.2 i B bs bc bU
    simpa only [← map_add,Prod.mk_add_mk,add_zero,zero_add,e] using t
  have prodDer (p : P) :
      fderiv ℝ B p (e,v i p) = A p*dψ p.1 + ψ p.1*H p := by
    have B' := (((ps.differentiable (by simp) p.1).hasFDerivAt.comp p
      (hasFDerivAt_fst (𝕜:=ℝ))).mul ((as.differentiable (by simp) p).hasFDerivAt))
    change fderiv ℝ ((ψ ∘ Prod.fst)*A) p (e,v i p) = _
    rw [B'.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',Function.comp_apply]
    exact add_comm _ _
  have cD : Continuous dψ := (ps.continuous_fderiv (by simp)).clm_apply continuous_const
  have kD : HasCompactSupport dψ := pc.fderiv_apply ℝ e
  obtain ⟨M,mM⟩ := cD.bounded_above_of_compact_support kD
  obtain ⟨N,mN⟩ := ps.continuous.bounded_above_of_compact_support pc
  have IA := (phase_variable_test_memLp (U:=U) (κ:=κ) hU as.continuous ac).integrable (by norm_num)
  have IH : Integrable H (phaseMeasure U κ) :=
    phase_boundary_c1_integrable hU hv i (as.of_le (by simp)) ac
  have IP : Integrable (fun p : P ↦ A p*dψ p.1) (phaseMeasure U κ) := by
    simpa only [mul_comm] using IA.bdd_mul (cD.comp continuous_fst).aestronglyMeasurable
      ⟨M,fun p : P ↦ mM p.1⟩
  have IQ : Integrable (fun p : P ↦ ψ p.1*H p) (phaseMeasure U κ) :=
    IH.bdd_mul (ps.continuous.comp continuous_fst).aestronglyMeasurable ⟨N,fun p : P ↦ mN p.1⟩
  simp_rw [prodDer] at L
  rw [integral_add IP IQ] at L
  unfold phaseMeasure at L
  rw [Measure.integral_compProd IP,Measure.integral_compProd IQ] at L
  simp_rw [integral_mul_const,integral_const_mul] at L
  have S := setIntegral_eq_integral_of_forall_compl_eq_zero (s:=U) (μ:=volume)
    (f:=fun x ↦ phaseVariableMoment κ A x * dψ x) (fun x hx ↦ by
      change phaseVariableMoment κ A x * fderiv ℝ ψ x e = 0
      rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (pu h)),ContinuousLinearMap.zero_apply,mul_zero])
  have R := setIntegral_eq_integral_of_forall_compl_eq_zero (s:=U) (μ:=volume)
    (f:=fun x ↦ ψ x * phaseVariableDerivative κ v i A x) (fun x hx ↦ by
      change ψ x * phaseVariableDerivative κ v i A x = 0
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (pu h)),zero_mul])
  change (∫ x in U, phaseVariableMoment κ A x*dψ x) +
    (∫ x in U, ψ x*phaseVariableDerivative κ v i A x) = 0 at L
  rw [S,R] at L
  change (∫ x, phaseVariableMoment κ A x*dψ x) = -(∫ x, phaseVariableDerivative κ v i A x*ψ x)
  simp_rw [mul_comm (phaseVariableDerivative κ v i A _)]
  linarith only [L]

#print axioms phase_variableMoment_memLp
#print axioms phase_variableDerivative_memLp
#print axioms phase_boundaryFunctional_eq_integral_variableDerivative
#print axioms finite_action_variableObservable_local_weak
end
end WassersteinHarmonicMapUniqueness
