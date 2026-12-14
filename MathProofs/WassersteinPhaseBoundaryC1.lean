import MathProofs.WassersteinPhaseMixture
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import MathProofs.WassersteinExpandingCutoff
import MathProofs.WassersteinCompactC1Approx

/-! Compact-support smoothing is valid for the actual finite-action
boundary functional. When the phase measure is compactly supported,
the cutoff can be removed and no support restriction on C¹ tests is needed. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1000000

variable {d q : ℕ} {U : Set (Coord d)}
local notation "P" => Phase d q
local notation "X" => Coord d
local notation "Y" => Coord q

/-- Ambient boundary term of the weak phase-space continuity equation. -/
def phaseBoundaryFunctional (U : Set X) (κ : Kernel X Y) (v : Fin d → P → Y)
    (i : Fin d) (A : P → ℝ) : ℝ :=
  ∫ p, fderiv ℝ A p (Pi.single i 1,v i p) ∂phaseMeasure U κ

def PhaseSameBoundaryFunctional (U : Set X) (κ η : Kernel X Y)
    (v w : Fin d → P → Y) : Prop :=
  ∀ i (A : P → ℝ), ContDiff ℝ ∞ A → HasCompactSupport A →
    phaseBoundaryFunctional U κ v i A = phaseBoundaryFunctional U η w i A

private theorem phase_boundary_speed_integrable {κ : Kernel X Y} [IsMarkovKernel κ] (hU : volume U < ⊤)
    {v : Fin d → P → Y} (hv : AdmissibleVelocity U κ v) (i : Fin d) :
    Integrable (fun p ↦ ‖((Pi.single i 1 : X),v i p)‖) (phaseMeasure U κ) := by
  haveI := phaseFinite U κ hU
  have m : MemLp (v i) 2 (phaseMeasure U κ) :=
    memLp_pi_iff.mpr (admissible_coordinate_memLp hv i)
  let e : X := Pi.single i 1
  apply ((integrable_const ‖e‖).add (m.integrable (by norm_num)).norm).mono'
  · exact (aemeasurable_const.prodMk (hv.1 i).aemeasurable).aestronglyMeasurable.norm
  · refine Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _),Prod.norm_def]
    exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

theorem phase_boundary_c1_integrable {κ : Kernel X Y} [IsMarkovKernel κ] (hU : volume U < ⊤)
    {v : Fin d → P → Y} (hv : AdmissibleVelocity U κ v) (i : Fin d)
    {A : P → ℝ} (as : ContDiff ℝ 1 A) (ac : HasCompactSupport A) :
    Integrable (fun p ↦ fderiv ℝ A p (Pi.single i 1,v i p)) (phaseMeasure U κ) := by
  let e : X := Pi.single i 1
  have cd := as.continuous_fderiv le_rfl
  obtain ⟨B,b⟩ := cd.bounded_above_of_compact_support (ac.fderiv ℝ)
  let R := max B 0
  refine ((phase_boundary_speed_integrable hU hv i).const_mul R).mono' ?_ ?_
  · exact (continuous_fst.clm_apply continuous_snd :
      Continuous (fun z : (P →L[ℝ] ℝ) × P ↦ z.1 z.2)).measurable.comp_aemeasurable
        (cd.measurable.aemeasurable.prodMk (aemeasurable_const.prodMk (hv.1 i).aemeasurable))
      |>.aestronglyMeasurable
  · refine Eventually.of_forall fun p ↦ ?_
    exact ((fderiv ℝ A p).le_opNorm (e,v i p)).trans
      (mul_le_mul_of_nonneg_right ((b p).trans (le_max_left _ _)) (norm_nonneg _))

theorem phase_boundaryFunctional_uniform_derivative_bound {κ : Kernel X Y} [IsMarkovKernel κ] (hU : volume U < ⊤)
    {v : Fin d → P → Y} (hv : AdmissibleVelocity U κ v) (i : Fin d)
    {A B : P → ℝ} (as : ContDiff ℝ 1 A) (ac : HasCompactSupport A)
    (bs : ContDiff ℝ 1 B) (bc : HasCompactSupport B)
    {ε : ℝ} (he : ∀ p, ‖fderiv ℝ A p - fderiv ℝ B p‖ ≤ ε) :
    dist (phaseBoundaryFunctional U κ v i A) (phaseBoundaryFunctional U κ v i B) ≤
      ε * ∫ p, ‖((Pi.single i 1 : X),v i p)‖ ∂phaseMeasure U κ := by
  let e : X := Pi.single i 1
  let F (p : P) := fderiv ℝ A p (e,v i p)
  let G (p : P) := fderiv ℝ B p (e,v i p)
  have IF : Integrable F (phaseMeasure U κ) := phase_boundary_c1_integrable hU hv i as ac
  have IG : Integrable G (phaseMeasure U κ) := phase_boundary_c1_integrable hU hv i bs bc
  rw [phaseBoundaryFunctional,phaseBoundaryFunctional,dist_eq_norm,← integral_sub IF IG,
    ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono (IF.sub IG).norm ((phase_boundary_speed_integrable hU hv i).const_mul ε) ?_
  intro p
  change ‖F p - G p‖ ≤ ε * ‖(e,v i p)‖
  rw [show F p - G p = (fderiv ℝ A p - fderiv ℝ B p) (e,v i p) from rfl]
  exact ((fderiv ℝ A p - fderiv ℝ B p).le_opNorm (e,v i p)).trans
    (mul_le_mul_of_nonneg_right (he p) (norm_nonneg _))

theorem phase_sameBoundaryFunctional_compact_c1 {κ η : Kernel X Y}
    [IsMarkovKernel κ] [IsMarkovKernel η] (hU : volume U < ⊤) {v w : Fin d → P → Y}
    (hv : AdmissibleVelocity U κ v) (hw : AdmissibleVelocity U η w)
    (h : PhaseSameBoundaryFunctional U κ η v w) (i : Fin d)
    {A : P → ℝ} (as : ContDiff ℝ 1 A) (ac : HasCompactSupport A) :
    phaseBoundaryFunctional U κ v i A = phaseBoundaryFunctional U η w i A := by
  let x := ∫ p, ‖((Pi.single i 1 : X),v i p)‖ ∂phaseMeasure U κ
  let y := ∫ p, ‖((Pi.single i 1 : X),w i p)‖ ∂phaseMeasure U η
  have hx : 0 ≤ x := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hy : 0 ≤ y := integral_nonneg (fun _ ↦ norm_nonneg _)
  have H : 0 < 1+x+y := by linarith
  apply eq_of_forall_dist_le
  intro δ hd
  let ε := δ/(1+x+y)
  have hε : 0 < ε := div_pos hd H
  obtain ⟨B,bs,bc,_,_,bd⟩ :=
    compactC1_smooth_approx as ac isOpen_univ (subset_univ _) hε
  have Bs : ContDiff ℝ 1 B := bs.of_le (by simp)
  have L := phase_boundaryFunctional_uniform_derivative_bound hU hv i Bs bc as ac bd
  have R := phase_boundaryFunctional_uniform_derivative_bound hU hw i Bs bc as ac bd
  calc
    dist (phaseBoundaryFunctional U κ v i A) (phaseBoundaryFunctional U η w i A)
        ≤ dist (phaseBoundaryFunctional U κ v i A) (phaseBoundaryFunctional U κ v i B)
            + dist (phaseBoundaryFunctional U κ v i B) (phaseBoundaryFunctional U η w i A) :=
          dist_triangle _ _ _
    _ ≤ ε*x + ε*y := by
      apply add_le_add
      · rw [dist_comm]
        exact L
      · rw [h i B bs bc]
        exact R
    _ ≤ δ := by
      have hle : x+y ≤ 1+x+y := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle hε.le
      rw [mul_add,show ε * (1+x+y) = δ by exact div_mul_cancel₀ δ (ne_of_gt H)] at hmul
      exact hmul

private theorem compact_phase_cutoff_one {K : Set P} (hK : IsCompact K) :
    ∃ χ : P → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∀ p ∈ K, χ =ᶠ[𝓝 p] fun _ ↦ 1 := by
  obtain ⟨R,hR⟩ := hK.bddAbove_image continuous_norm.continuousOn
  let r := max R 0 + 1
  have hr : 0 < r := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
  refine ⟨expandingTargetCutoff P r,expandingTargetCutoff_smooth _ _,
    expandingTargetCutoff_compact _ hr.ne',?_⟩
  intro p hp
  apply expandingTargetCutoff_eventually_one
  have h := (hR (mem_image_of_mem _ hp)).trans (le_max_left R 0)
  dsimp [r]
  linarith

theorem phase_boundary_c1_integrable_of_phase_compact {κ : Kernel X Y} [IsMarkovKernel κ]
    (hU : volume U < ⊤) {v : Fin d → P → Y} (hv : AdmissibleVelocity U κ v)
    {K : Set P} (hk : IsCompact K) (hae : ∀ᵐ p ∂phaseMeasure U κ, p ∈ K)
    (i : Fin d) {A : P → ℝ} (as : ContDiff ℝ 1 A) :
    Integrable (fun p ↦ fderiv ℝ A p (Pi.single i 1,v i p)) (phaseMeasure U κ) := by
  obtain ⟨χ,χs,χc,χone⟩ := compact_phase_cutoff_one hk
  let B := χ*A
  have Bs : ContDiff ℝ 1 B := (χs.of_le (by simp)).mul as
  have Bc : HasCompactSupport B := χc.mul_right
  refine (phase_boundary_c1_integrable hU hv i Bs Bc).congr ?_
  filter_upwards [hae] with p hp
  have e : B =ᶠ[𝓝 p] A := (χone p hp).mono fun z hz ↦ by simp [B,Pi.mul_apply,hz]
  exact congrArg (fun F : P →L[ℝ] ℝ ↦ F (Pi.single i 1,v i p)) e.fderiv_eq

theorem phase_sameBoundaryFunctional_c1_of_phase_compact {κ η : Kernel X Y}
    [IsMarkovKernel κ] [IsMarkovKernel η] (hU : volume U < ⊤) {v w : Fin d → P → Y}
    (hv : AdmissibleVelocity U κ v) (hw : AdmissibleVelocity U η w)
    (h : PhaseSameBoundaryFunctional U κ η v w) {K : Set P} (hk : IsCompact K)
    (hae : ∀ᵐ p ∂phaseMeasure U κ, p ∈ K) (hae' : ∀ᵐ p ∂phaseMeasure U η, p ∈ K)
    (i : Fin d) {A : P → ℝ} (as : ContDiff ℝ 1 A) :
    phaseBoundaryFunctional U κ v i A = phaseBoundaryFunctional U η w i A := by
  obtain ⟨χ,χs,χc,χone⟩ := compact_phase_cutoff_one hk
  let B := χ*A
  have Bs : ContDiff ℝ 1 B := (χs.of_le (by simp)).mul as
  have Bc : HasCompactSupport B := χc.mul_right
  have d (p : P) (hp : p ∈ K) : fderiv ℝ B p = fderiv ℝ A p := by
    have e : B =ᶠ[𝓝 p] A := (χone p hp).mono fun z hz ↦ by simp [B,Pi.mul_apply,hz]
    exact e.fderiv_eq
  have L : phaseBoundaryFunctional U κ v i A = phaseBoundaryFunctional U κ v i B := by
    rw [phaseBoundaryFunctional,phaseBoundaryFunctional]
    exact integral_congr_ae (hae.mono fun p hp ↦ by
      change fderiv ℝ A p (Pi.single i 1,v i p) = fderiv ℝ B p (Pi.single i 1,v i p)
      rw [d p hp])
  have R : phaseBoundaryFunctional U η w i A = phaseBoundaryFunctional U η w i B := by
    rw [phaseBoundaryFunctional,phaseBoundaryFunctional]
    exact integral_congr_ae (hae'.mono fun p hp ↦ by
      change fderiv ℝ A p (Pi.single i 1,w i p) = fderiv ℝ B p (Pi.single i 1,w i p)
      rw [d p hp])
  exact L.trans ((phase_sameBoundaryFunctional_compact_c1 hU hv hw h i Bs Bc).trans R.symm)

#print axioms phase_boundary_c1_integrable
#print axioms phase_boundaryFunctional_uniform_derivative_bound
#print axioms phase_sameBoundaryFunctional_compact_c1
#print axioms phase_boundary_c1_integrable_of_phase_compact
#print axioms phase_sameBoundaryFunctional_c1_of_phase_compact
end
end WassersteinHarmonicMapUniqueness
