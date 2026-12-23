import MathProofs.WassersteinPhaseEuclideanWeak
import MathProofs.WassersteinVariableCollarBoundary

/-! A source-dependent observable difference, with zero representatives
outside the source, has its actual weak gradient inside the Euclidean
source. This is the input for the physical Lipschitz trace theorem. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology BigOperators InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1300000
variable {d q : ℕ}
local notation "E" => SourceEuclidean d
local notation "X" => Coord d
local notation "Y" => Coord q
local notation "P" => Phase d q
local notation "ℒ" => (volume : Measure E)
local notation "T" => (phaseCoordinatesToEuclidean d)

theorem weakDirectionalDerivative_indicator_source {U : Set X} {a b : X → ℝ} {e : X}
    (h : weakDirectionalDerivative volume U e a b) :
    weakDirectionalDerivative volume U e (U.indicator a) (U.indicator b) := by
  intro ψ ps pc hs
  have J := h ψ ps pc hs
  have L : (fun x ↦ U.indicator a x*fderiv ℝ ψ x e) =
      (fun x ↦ a x*fderiv ℝ ψ x e) := by
    funext x
    change U.indicator a x*fderiv ℝ ψ x e = _
    by_cases hu : x ∈ U
    · rw [indicator_of_mem hu]
    · rw [fderiv_of_notMem_tsupport ℝ (fun z ↦ hu (hs z)),ContinuousLinearMap.zero_apply,
        mul_zero,mul_zero]
  have R : (fun x ↦ U.indicator b x*ψ x) = (fun x ↦ b x*ψ x) := by
    funext x
    change U.indicator b x*ψ x = _
    by_cases hu : x ∈ U
    · rw [indicator_of_mem hu]
    · rw [image_eq_zero_of_notMem_tsupport (fun z ↦ hu (hs z)),mul_zero,mul_zero]
  simp only [L,R]
  exact J

theorem phase_local_weak_of_basis {Ω : Set E} {f : E → ℝ} {g : Fin d → E → ℝ}
    (mf : MemLp f 2 ℒ) (mg : ∀ i, MemLp (g i) 2 ℒ)
    (h : ∀ i, weakDirectionalDerivative ℒ Ω (T (Pi.single i 1)) f (g i)) :
    MemLp (fun x ↦ T (fun i ↦ g i x)) 2 ℒ ∧
      ∀ z, weakDirectionalDerivative ℒ Ω z f
        (directionGrad (fun x ↦ T (fun i ↦ g i x)) z) := by
  refine ⟨?_,?_⟩
  · apply memLp_piLp_iff.mpr
    intro i
    exact mg i
  · intro z ψ ps pc pp
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    have EI (i : Fin d) : T (Pi.single i (1:ℝ)) = e i := by
      rw [EuclideanSpace.basisFun_apply]
      ext j
      rfl
    have H (i : Fin d) := h i ψ ps pc pp
    simp_rw [EI] at H
    have Z : ∑ i : Fin d, z i • e i = z := by
      simpa only [e,EuclideanSpace.basisFun_repr] using e.sum_repr z
    have df (x : E) : fderiv ℝ ψ x z = ∑ i : Fin d, z i * fderiv ℝ ψ x (e i) := by
      conv_lhs => rw [← Z]
      simp only [_root_.map_sum,map_smul,smul_eq_mul]
    have dg (x : E) : directionGrad (fun y ↦ T (fun i ↦ g i y)) z x =
        ∑ i : Fin d, z i * g i x := by
      rw [directionGrad, real_inner_comm, PiLp.inner_apply]
      simp [phaseCoordinatesToEuclidean, RCLike.inner_apply, mul_comm]
    have intf (i : Fin d) : Integrable
        (fun x ↦ f x * fderiv ℝ ψ x (e i)) ℒ := by
      have hcont : Continuous (fun x : E ↦ fderiv ℝ ψ x (e i)) :=
        (ps.continuous_fderiv (by simp)).clm_apply continuous_const
      have nh : MemLp (fun x : E ↦ fderiv ℝ ψ x (e i)) 2 ℒ :=
        hcont.memLp_of_hasCompactSupport (pc.fderiv_apply ℝ (e i))
      exact mf.integrable_mul nh
    have intg (i : Fin d) : Integrable (fun x ↦ g i x * ψ x) ℒ :=
      (mg i).integrable_mul (show MemLp ψ 2 ℒ from ps.continuous.memLp_of_hasCompactSupport pc)
    simp_rw [df,dg,Finset.mul_sum,Finset.sum_mul]
    simp_rw [show ∀ x i, f x * (z i * fderiv ℝ ψ x (e i)) =
        z i * (f x * fderiv ℝ ψ x (e i)) from fun x i ↦ by ring,
      show ∀ x i, z i * g i x * ψ x = z i * (g i x * ψ x) from fun x i ↦ by ring]
    rw [integral_finset_sum _ (fun i _ ↦ (intf i).const_mul _),
      integral_finset_sum _ (fun i _ ↦ (intg i).const_mul _)]
    simp_rw [integral_const_mul,H,mul_neg]
    simp

theorem weakDirectionalDerivative_coordinate_to_physical_local {Ω : Set E} {a b : X → ℝ} (i : Fin d)
    (h : weakDirectionalDerivative volume (T ⁻¹' Ω) (Pi.single i 1) a b) :
    weakDirectionalDerivative ℒ Ω (T (Pi.single i 1)) (a ∘ (T).symm) (b ∘ (T).symm) := by
  intro ψ ps pc pΩ
  have ps' : ContDiff ℝ ∞ (ψ ∘ T) := ps.comp (T).contDiff
  have pc' : HasCompactSupport (ψ ∘ T) := pc.comp_homeomorph (T).toHomeomorph
  have pt : tsupport (ψ ∘ T) ⊆ T ⁻¹' Ω := by
    refine (closure_minimal (t:=T ⁻¹' tsupport ψ) ?_
      ((isClosed_tsupport ψ).preimage (T).continuous)).trans (preimage_mono pΩ)
    intro x hx
    exact subset_closure hx
  have H := h (ψ ∘ T) ps' pc' pt
  have D (x : X) : fderiv ℝ (ψ ∘ T) x (Pi.single i 1) =
      fderiv ℝ ψ (T x) (T (Pi.single i 1)) := by
    have J := ((ps.differentiable (by simp) (T x)).hasFDerivAt.comp x
      ((T).toContinuousLinearMap.hasFDerivAt (x:=x))).fderiv
    rw [J] <;> rfl
  simp_rw [D] at H
  let L (x : E) := a ((T).symm x) * fderiv ℝ ψ x (T (Pi.single i 1))
  let R (x : E) := b ((T).symm x) * ψ x
  have mp := phase_coordinate_measurePreserving (d:=d)
  have em := (T).toHomeomorph.measurableEmbedding
  have l := mp.integral_comp em L
  have r := mp.integral_comp em R
  change (∫ x, L x ∂ℒ) = -(∫ x, R x ∂ℒ)
  rw [← l,← r]
  simpa only [L,R,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using H

theorem phase_variableObservable_difference_physical_local_weakL2 {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω)
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {v w : Fin d → P → Y}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v) (hw : AdmissibleVelocity (T ⁻¹' Ω) η w)
    {A : P → ℝ} (as : ContDiff ℝ ∞ A) (ac : HasCompactSupport A) :
    let U := T ⁻¹' Ω
    let f := (U.indicator (phaseVariableMoment κ A - phaseVariableMoment η A)) ∘ (T).symm
    let N (i : Fin d) := U.indicator (phaseVariableDerivative κ v i A - phaseVariableDerivative η w i A)
    let G (x : E) := T (fun i ↦ N i ((T).symm x))
    MemLp f 2 ℒ ∧ MemLp G 2 ℒ ∧
      ∀ z : E, weakDirectionalDerivative ℒ Ω z f (directionGrad G z) := by
  let U := T ⁻¹' Ω
  let f := U.indicator (phaseVariableMoment κ A - phaseVariableMoment η A)
  let N (i : Fin d) := U.indicator (phaseVariableDerivative κ v i A - phaseVariableDerivative η w i A)
  have mu : MeasurableSet U := oΩ.measurableSet.preimage (T).continuous.measurable
  have bu : Bornology.IsBounded U := by
    have eq : U = (T).symm '' Ω := by
      ext x
      constructor
      · intro hx
        exact ⟨T x,hx,(T).symm_apply_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        change T ((T).symm y) ∈ Ω
        simpa only [(T).apply_symm_apply] using hy
    rw [eq]
    exact (T).symm.toContinuousLinearMap.lipschitz.isBounded_image bΩ
  have hU : volume U < ⊤ := bu.measure_lt_top
  have a1 : ContDiff ℝ 1 A := as.of_le (by simp)
  have mp := (phase_coordinate_measurePreserving (d:=d)).symm (T).toHomeomorph.toMeasurableEquiv
  have mF : MemLp (f ∘ (T).symm) 2 ℒ :=
    ((memLp_indicator_iff_restrict mu).mpr
      ((phase_variableMoment_memLp (κ:=κ) hU as.continuous ac).sub
        (phase_variableMoment_memLp (κ:=η) hU as.continuous ac))).comp_measurePreserving mp
  have mN (i : Fin d) : MemLp (N i ∘ (T).symm) 2 ℒ :=
    ((memLp_indicator_iff_restrict mu).mpr
      ((phase_variableDerivative_memLp hU hv i a1 ac).sub
        (phase_variableDerivative_memLp hU hw i a1 ac))).comp_measurePreserving mp
  exact ⟨mF,phase_local_weak_of_basis mF mN (fun i ↦
    weakDirectionalDerivative_coordinate_to_physical_local i
      (weakDirectionalDerivative_indicator_source
        (finite_action_variableObservable_difference_local_weak hU hv hw i as ac)))⟩

#print axioms weakDirectionalDerivative_indicator_source
#print axioms phase_local_weak_of_basis
#print axioms weakDirectionalDerivative_coordinate_to_physical_local
#print axioms phase_variableObservable_difference_physical_local_weakL2
end
end WassersteinHarmonicMapUniqueness
