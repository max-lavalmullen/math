import MathProofs.WassersteinAntipodalGraphMeasure
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The kinetic upper bound uses the two actual labelled smooth
trajectories and exactly their scalar Dirichlet energy. -/
open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2000000

def atomVelocity {d q : ℕ} (a : Coord d → Coord q) (i : Fin d) (p : Phase d q) : Coord q :=
  if p.2 = a p.1 then fderiv ℝ a p.1 (Pi.single i 1) else -(fderiv ℝ a p.1 (Pi.single i 1))

theorem atomVelocity_measurable {d q : ℕ} {a : Coord d → Coord q} (ha : ContDiff ℝ 1 a)
    (i : Fin d) : Measurable (atomVelocity a i) := by
  let b : Coord d → Coord q := fun x ↦ fderiv ℝ a x (Pi.single i 1)
  have mb : Measurable (fun p : Phase d q ↦ b p.1) :=
    (((ha.continuous_fderiv le_rfl).clm_apply continuous_const).comp continuous_fst).measurable
  exact mb.ite (measurableSet_eq_fun measurable_snd (ha.continuous.measurable.comp measurable_fst)) mb.neg

theorem atomVelocity_pos {d q : ℕ} (a : Coord d → Coord q) (i : Fin d) (x : Coord d) :
    atomVelocity a i (x,a x) = fderiv ℝ a x (Pi.single i 1) := by simp [atomVelocity]

theorem atomVelocity_neg {d q : ℕ} (a : Coord d → Coord q) (i : Fin d) (x : Coord d)
    (h : a x ≠ -a x) : atomVelocity a i (x,-a x) = -(fderiv ℝ a x (Pi.single i 1)) := by
  simp [atomVelocity,Ne.symm h]

def atomPathDensity {d q : ℕ} (a : Coord d → Coord q) (x : Coord d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin q, (fderiv ℝ a x (Pi.single i 1) j)^2

theorem exact_antipodal_kineticAction {d q : ℕ} {Ω : Set (Coord d)} (hΩ : MeasurableSet Ω)
    {a : Coord d → Coord q} (ha : ContDiff ℝ 1 a) (sep : ∀ x∈Ω, a x ≠ -a x) :
    kineticAction Ω (antipodalKernel a ha.continuous.measurable) (atomVelocity a) =
      (1/2 : ℝ≥0∞) * ∫⁻ x in Ω,ENNReal.ofReal (atomPathDensity a x) := by
  let F (p : Phase d q) := ENNReal.ofReal (∑ i : Fin d, ∑ j : Fin q, (atomVelocity a i p j)^2)
  have MF : Measurable F := (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    (((measurable_pi_apply j).comp (atomVelocity_measurable ha i)).pow_const 2)).ennreal_ofReal
  have A (x : Coord d) : F (x,a x) = ENNReal.ofReal (atomPathDensity a x) := by
    simp [F,atomPathDensity,atomVelocity_pos]
  have B : ∀ᵐ x ∂volume.restrict Ω, F (x,-a x) = ENNReal.ofReal (atomPathDensity a x) := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    simp [F,atomPathDensity,atomVelocity_neg _ _ _ (sep x hx),neg_sq]
  change (1/2:ℝ≥0∞) * (∫⁻ p,F p ∂phaseMeasure Ω (antipodalKernel a ha.continuous.measurable)) = _
  rw [antipodal_phase_two_graphs,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure]
  have mp : Measurable (fun x : Coord d ↦ (x,a x)) := measurable_id.prodMk ha.continuous.measurable
  have mn : Measurable (fun x : Coord d ↦ (x,-a x)) := measurable_id.prodMk ha.continuous.measurable.neg
  rw [lintegral_map MF mp,lintegral_map MF mn]
  simp_rw [A,lintegral_congr_ae B,smul_eq_mul,← add_mul]
  have E : (1/2:ℝ≥0∞)+1/2=1 := by
    rw [← two_mul,div_eq_mul_inv,one_mul,ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  rw [E,one_mul]

theorem compact_directional_integral_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (e : E) :
    (∫ x, fderiv ℝ f x e ∂μ) = 0 := by
  have C : Continuous (fun x ↦ fderiv ℝ f x e) :=
    (hf.continuous_fderiv le_rfl).clm_apply continuous_const
  have K : HasCompactSupport (fun x ↦ fderiv ℝ f x e) :=
    (hfc.fderiv ℝ).comp_left (g:=fun A : E →L[ℝ] ℝ ↦ A e) (by simp)
  have I := C.integrable_of_hasCompactSupport K (μ:=μ)
  have J := hf.continuous.integrable_of_hasCompactSupport hfc (μ:=μ)
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f:=fun _ : E ↦ (1:ℝ))
    (g:=f) (v:=e) (μ:=μ) (by simp) (by simpa using I) (by simpa using J)
    (differentiable_const (1:ℝ)) (hf.differentiable le_rfl)

#print axioms exact_antipodal_kineticAction
#print axioms compact_directional_integral_zero
end
end WassersteinHarmonicMapUniqueness
