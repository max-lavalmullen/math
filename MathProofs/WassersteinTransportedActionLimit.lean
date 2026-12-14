import MathProofs.WassersteinTransportedTestLimit
import MathProofs.WassersteinWeakHilbertLimit

/-! Lower closure of the genuine kinetic weak constraint for converging
pushforward laws, at a fixed finite energy budget. Pulling everything
back to the same latent L² space avoids comparisons of unrelated
velocity representatives on changing measures. -/
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {d q : ℕ}

set_option maxHeartbeats 700000 in
theorem phase_action_closed_along_pointwise_maps {Ω : Set (Coord d)}
    {ρ : Measure (Phase d q)} [IsFiniteMeasure ρ]
    {κ : ℕ → Kernel (Coord d) (Coord q)} {κ₀ : Kernel (Coord d) (Coord q)}
    [∀ n, IsFiniteMeasure (phaseMeasure Ω (κ n))] [IsFiniteMeasure (phaseMeasure Ω κ₀)]
    {S : ℕ → Phase d q → Phase d q} {S₀ : Phase d q → Phase d q}
    (hs : ∀ n, MeasurePreserving (S n) ρ (phaseMeasure Ω (κ n)))
    (h₀ : MeasurePreserving S₀ ρ (phaseMeasure Ω κ₀))
    (h : ∀ z, Tendsto (fun n ↦ S n z) atTop (𝓝 (S₀ z))) {R : ℝ} (hR : 0 ≤ R)
    (hV : ∀ n, ∃ v : Fin d → Phase d q → Coord q, AdmissibleVelocity Ω (κ n) v ∧
      kineticAction Ω (κ n) v ≤ ENNReal.ofReal ((1/2 : ℝ)*R^2)) :
    ∃ w : Fin d → Phase d q → Coord q, AdmissibleVelocity Ω κ₀ w ∧
      kineticAction Ω κ₀ w ≤ ENNReal.ofReal ((1/2 : ℝ)*R^2) := by
  choose v hv hK using hV
  let u (n : ℕ) : HilbertField (phaseMeasure Ω (κ n)) := packAdmissibleField (hv n)
  let V (n : ℕ) : HilbertField ρ := phaseFieldPull (hs n) (u n)
  have hU (n : ℕ) : ‖V n‖ ≤ R := by
    have H := hK n
    have E : kineticAction Ω (κ n) (fieldRepresentative _ (u n)) = kineticAction Ω (κ n) (v n) :=
      kineticAction_congr_fields (packAdmissibleField_ae (hv n))
    rw [← E,kineticAction_fieldRepresentative] at H
    have L : (1/2 : ℝ)*‖u n‖^2 ≤ (1/2 : ℝ)*R^2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H
    rw [show ‖V n‖ = ‖u n‖ from phaseFieldPull_norm (hs n) (u n)]
    nlinarith [norm_nonneg (u n)]
  let a (n : ℕ) (t : WeakTest Ω q) :=
    phaseFieldPull (hs n) (weakTestRepresenter (ν := phaseMeasure Ω (κ n)) t)
  let a₀ (t : WeakTest Ω q) := phaseFieldPull h₀ (weakTestRepresenter (ν := phaseMeasure Ω κ₀) t)
  let b (n : ℕ) (t : WeakTest Ω q) := weakFieldRhs (phaseMeasure Ω (κ n)) t
  let b₀ (t : WeakTest Ω q) := weakFieldRhs (phaseMeasure Ω κ₀) t
  have A (n : ℕ) (t : WeakTest Ω q) : inner ℝ (V n) (a n t) = b n t := by
    change inner ℝ (phaseFieldPull (hs n) (u n))
      (phaseFieldPull (hs n) (weakTestRepresenter (ν := phaseMeasure Ω (κ n)) t)) = _
    rw [phaseFieldPull_inner,weakTestRepresenter_pairing]
    exact packAdmissibleField_mem_tests (hv n) t
  obtain ⟨w,hn,hw⟩ :=
    bounded_hilbert_fields_limit_tests hU (fun t ↦ transported_weak_test_tendsto hs h₀ h t)
      (fun t ↦ transported_weak_rhs_tendsto hs h₀ h t) A
  let w₀ := phaseFieldPush h₀ w
  have test : w₀ ∈ affineTests (weakFieldOperator (Ω := Ω) (phaseMeasure Ω κ₀))
      (weakFieldRhs (phaseMeasure Ω κ₀)) := by
    intro t
    rw [← weakTestRepresenter_pairing]
    change inner ℝ (phaseFieldPush h₀ w) (weakTestRepresenter (ν := phaseMeasure Ω κ₀) t) = _
    rw [phaseFieldPush_inner]
    exact hw t
  refine ⟨fieldRepresentative _ w₀, (fieldRepresentative_admissible_iff w₀).2 test,?_⟩
  rw [kineticAction_fieldRepresentative]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((phaseFieldPush_norm_sq_le h₀ w).trans (pow_le_pow_left₀ (norm_nonneg _) hn _)) (by norm_num))

#print axioms phase_action_closed_along_pointwise_maps
end
end WassersteinHarmonicMapUniqueness
