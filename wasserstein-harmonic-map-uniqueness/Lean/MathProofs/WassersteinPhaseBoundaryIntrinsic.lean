import MathProofs.WassersteinVectorBoundaryC1
import MathProofs.WassersteinSmoothPlateau
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.SigmaCompact

/-! The boundary functional is intrinsic to the kernel on any open
finite-volume source: localize in the source, subtract the two interior
equations, then use dominated convergence on the remaining velocity term. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1000000
variable {d q : ℕ} {U : Set (Coord d)}
local notation "X" => Coord d
local notation "Y" => Coord q
local notation "P" => Phase d q

theorem source_exhaustion_plateau_exists (oU : IsOpen U) :
    ∃ χ : ℕ → X → ℝ,
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧ tsupport (χ n) ⊆ U) ∧
      (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧ (∀ x ∈ U, ∀ᶠ n in atTop, χ n x = 1) := by
  letI : LocallyCompactSpace U := oU.locallyCompactSpace
  let K := CompactExhaustion.choice U
  let L (n : ℕ) : Set X := Subtype.val '' (K n)
  have lc (n : ℕ) : IsCompact (L n) := (K.isCompact n).image continuous_subtype_val
  have ls (n : ℕ) : L n ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact x.property
  choose χ hs hc hp hb h1 using fun n : ℕ ↦ compact_exists_smooth_plateau (lc n) oU (ls n)
  refine ⟨χ,fun n ↦ ⟨hs n,hc n,hp n⟩,hb,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := K.exists_mem (⟨x,hx⟩ : U)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact h1 m x ⟨⟨x,hx⟩,K.subset hm hn,rfl⟩

theorem phase_boundaryFunctional_velocity_independent {κ : Kernel X Y} [IsMarkovKernel κ] (oU : IsOpen U) (hU : volume U < ⊤)
    {v w : Fin d → P → Y} (hv : AdmissibleVelocity U κ v) (hw : AdmissibleVelocity U κ w) :
    PhaseSameBoundaryFunctional U κ κ v w := by
  intro i A as ac
  obtain ⟨χ,hs,hb,h1⟩ := source_exhaustion_plateau_exists oU
  let e : X := Pi.single i 1
  let F (p : P) := fderiv ℝ A p (e,v i p)
  let G (p : P) := fderiv ℝ A p (e,w i p)
  have IF : Integrable F (phaseMeasure U κ) := phase_boundary_c1_integrable hU hv i (as.of_le (by simp)) ac
  have IG : Integrable G (phaseMeasure U κ) := phase_boundary_c1_integrable hU hw i (as.of_le (by simp)) ac
  let H := F-G
  have IH : Integrable H (phaseMeasure U κ) := IF.sub IG
  let φ (n : ℕ) (p : P) := χ n p.1
  let B (n : ℕ) (p : P) := φ n p * A p
  have cv (n : ℕ) : ContDiff ℝ ∞ (φ n) :=
    (hs n).1.comp contDiff_fst
  have cB (n : ℕ) : ContDiff ℝ ∞ (B n) := (cv n).mul as
  have bC (n : ℕ) : HasCompactSupport (B n) := ac.mul_left
  have bS (n : ℕ) : tsupport (B n) ⊆ U ×ˢ (univ : Set Y) := by
    let L : Set P := Prod.fst ⁻¹' tsupport (χ n)
    have hL : IsClosed L := (isClosed_tsupport (χ n)).preimage continuous_fst
    refine (closure_minimal (s:=Function.support (B n)) (t:=L) ?_ hL).trans ?_
    · intro p hp
      exact subset_closure (left_ne_zero_of_mul hp)
    · intro p hp
      exact ⟨(hs n).2.2 hp,mem_univ _⟩
  have hzero (n : ℕ) : (∫ p,φ n p*H p ∂phaseMeasure U κ) = 0 := by
    let V (p : P) := (e,v i p)
    let W (p : P) := (e,w i p)
    have IX := phase_boundary_c1_integrable hU hv i ((cB n).of_le (by simp)) (bC n)
    have IY := phase_boundary_c1_integrable hU hw i ((cB n).of_le (by simp)) (bC n)
    have eq (p : P) :
        fderiv ℝ (B n) p (V p)-fderiv ℝ (B n) p (W p) = φ n p*H p := by
      have pe := ((hs n).1.differentiable (by simp) p.1).hasFDerivAt.comp p
        (hasFDerivAt_fst (𝕜:=ℝ))
      have h := pe.mul ((as.differentiable (by simp) p).hasFDerivAt)
      change fderiv ℝ ((χ n ∘ Prod.fst) * A) p (V p) -
        fderiv ℝ ((χ n ∘ Prod.fst) * A) p (W p) = _
      rw [h.fderiv]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,Function.comp_apply,ContinuousLinearMap.coe_fst']
      change φ n p * F p + A p * _ - (φ n p * G p + A p * _) = _
      dsimp [H,Pi.sub_apply]
      ring
    simp_rw [← eq]
    rw [integral_sub IX IY]
    have V0 := hv.2.2 i (B n) (cB n) (bC n) (bS n)
    have W0 := hw.2.2 i (B n) (cB n) (bC n) (bS n)
    simp only [← map_add,Prod.mk_add_mk,add_zero,zero_add] at V0 W0
    rw [V0,W0,sub_zero]
  have t : Tendsto (fun n ↦ ∫ p,φ n p*H p ∂phaseMeasure U κ) atTop
      (𝓝 (∫ p,H p ∂phaseMeasure U κ)) := by
    apply tendsto_integral_of_dominated_convergence (fun p ↦ ‖H p‖)
    · intro n
      exact (cv n).continuous.measurable.aestronglyMeasurable.mul IH.aestronglyMeasurable
    · exact IH.norm
    · intro n
      refine Eventually.of_forall fun p ↦ ?_
      rw [norm_mul,Real.norm_of_nonneg (hb n p.1).1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb n p.1).2 (norm_nonneg (H p))
    · have AE : ∀ᵐ p ∂phaseMeasure U κ, p.1 ∈ U := by
        apply Measure.ae_compProd_of_ae_ae (oU.measurableSet.preimage measurable_fst)
        exact (ae_restrict_mem oU.measurableSet).mono
          fun _ hx ↦ Eventually.of_forall (fun _ ↦ hx)
      filter_upwards [AE] with p hp
      apply tendsto_const_nhds.congr'
      filter_upwards [h1 p.1 hp] with n hn
      simp [φ,hn]
  simp only [hzero] at t
  have zero := tendsto_nhds_unique t tendsto_const_nhds
  change (∫ p,F p - G p ∂phaseMeasure U κ) = 0 at zero
  rw [integral_sub IF IG,sub_eq_zero] at zero
  exact zero

theorem phaseVectorBoundaryFunctional_velocity_independent {κ : Kernel X Y}
    [IsMarkovKernel κ] (oU : IsOpen U) (bU : Bornology.IsBounded U)
    {K : Set Y} (cK : IsCompact K) (hκ : ∀ᵐ x ∂(volume.restrict U), κ x Kᶜ = 0)
    {v w : Fin d → P → Y} (hv : AdmissibleVelocity U κ v) (hw : AdmissibleVelocity U κ w)
    {A : P → X} (as : ContDiff ℝ 1 A) :
    phaseVectorBoundaryFunctional U κ v A = phaseVectorBoundaryFunctional U κ w A := by
  exact (phase_sameBoundaryFunctional_iff_vector_c1 hv hw oU.measurableSet bU cK hκ hκ).mp
    (phase_boundaryFunctional_velocity_independent oU (bU.measure_lt_top (μ := volume)) hv hw) A as

#print axioms source_exhaustion_plateau_exists
#print axioms phase_boundaryFunctional_velocity_independent
#print axioms phaseVectorBoundaryFunctional_velocity_independent
end
end WassersteinHarmonicMapUniqueness
