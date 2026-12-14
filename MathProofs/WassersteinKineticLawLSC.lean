import MathProofs.WassersteinKineticDualBound
import MathProofs.WassersteinPhaseLawLimit

/-! Weak convergence fiber by fiber implies the sharp kinetic liminf.
The tests are fixed while the laws vary; no exchange of the spatial
difference-quotient scale and the law-convergence limit is needed. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1900000
variable {d q : ℕ} {K : Set (Coord q)} {Ω : Set (Coord d)}
local notation "X" => Coord d
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K
local notation "L" => Measure.restrict (volume : Measure X) Ω

theorem finite_norm_bounds_sum {J A : Type*} [Fintype J] {g : J → A → ℝ}
    (h : ∀ j, ∃ B, ∀ x, ‖g j x‖ ≤ B) : ∃ B, ∀ x, ‖∑ j, g j x‖ ≤ B := by
  classical
  choose b hb using h
  exact ⟨∑ j, b j,fun x ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ ↦ hb j x))⟩

theorem kinetic_liminf_of_fiber_weak_convergence {I : Type*} {l : Filter I} [l.IsCountablyGenerated] [NeBot l]
    [IsFiniteMeasure (L)] (κs : I → Kernel X Y) (κ : Kernel X Y)
    (mk : ∀ i, IsMarkovKernel (κs i)) [IsMarkovKernel κ]
    (a : I → X → P) (b : X → P)
    (ea : ∀ i x, κs i x = confinedLaw (a i x))
    (eb : ∀ x, κ x = confinedLaw (b x))
    (hb : ∀ᵐ x ∂L, Tendsto (fun i ↦ a i x) l (𝓝 (b x))) :
    dirichletEnergy Ω κ ≤ liminf (fun i ↦ dirichletEnergy Ω (κs i)) l := by
  classical
  let E := liminf (fun i ↦ dirichletEnergy Ω (κs i)) l
  by_cases H : E = ⊤
  · change dirichletEnergy Ω κ ≤ E
    rw [H]; exact le_top
  letI : IsFiniteMeasure (phaseMeasure Ω κ) := ⟨by
    rw [phaseMeasure,Measure.compProd_apply_univ]; exact measure_lt_top _ _⟩
  change dirichletEnergy Ω κ ≤ E
  rw [← ENNReal.ofReal_toReal H]
  apply dirichletEnergy_le_finite_weak_dual _ ENNReal.toReal_nonneg
  intro c
  let F (z : Phase d q) := ∑ i : Fin d, fderiv ℝ (weakJointTest c i) z (Pi.single i 1,0)
  let G (z : Phase d q) := ∑ i : Fin d, ∑ j : Fin q,
    (fderiv ℝ (weakJointTest c i) z (0,Pi.single j 1))^2
  have cd (i : Fin d) (v : Phase d q) :
      Continuous (fun z ↦ fderiv ℝ (weakJointTest c i) z v) :=
    ((weakJointTest_contDiff c i).continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have Bd (i : Fin d) (v : Phase d q) :
      ∃ B, ∀ z, ‖fderiv ℝ (weakJointTest c i) z v‖ ≤ B :=
    (HasCompactSupport.fderiv_apply ℝ (weakJointTest_compact c i) v).exists_bound_of_continuous (cd i v)
  have cF : Continuous F := continuous_finset_sum _ fun i _ ↦ cd i _
  have cG : Continuous G :=
    continuous_finset_sum _ fun i _ ↦ continuous_finset_sum _ fun j _ ↦ (cd i _).pow 2
  obtain ⟨BF,bF⟩ := finite_norm_bounds_sum (fun i : Fin d ↦ Bd i (Pi.single i 1,0))
  have bdG : ∃ B, ∀ z, ‖G z‖ ≤ B := by
    apply finite_norm_bounds_sum
    intro i
    apply finite_norm_bounds_sum
    intro j
    obtain ⟨B,hB⟩ := Bd i (0,Pi.single j 1)
    refine ⟨B^2,fun x ↦ ?_⟩
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
  obtain ⟨BG,bG⟩ := bdG
  have fLim := bounded_phase_test_limit cF bF κs κ mk a b ea eb hb
  have gLim := bounded_phase_test_limit cG bG κs κ mk a b ea eb hb
  let D (μ : Kernel X Y) : ℝ :=
    -(∫ z, F z ∂phaseMeasure Ω μ) - (∫ z, G z ∂phaseMeasure Ω μ)/2
  have dLim : Tendsto (fun i ↦ D (κs i)) l (𝓝 (D κ)) :=
    fLim.neg.sub (gLim.div_const 2)
  have eq (μ : Kernel X Y) [IsFiniteMeasure (phaseMeasure Ω μ)] :
      D μ = dualRhs (weakFieldRhs (phaseMeasure Ω μ)) c -
        ‖dualCombo (weakRieszTest (phaseMeasure Ω μ)) c‖^2/2 := by
    unfold D
    rw [weakJointTest_combo_rhs,weakJointTest_combo_norm_sq]
  have bound (i : I) : ENNReal.ofReal (D (κs i)) ≤ dirichletEnergy Ω (κs i) := by
    letI := mk i
    letI : IsFiniteMeasure (phaseMeasure Ω (κs i)) := ⟨by
      rw [phaseMeasure,Measure.compProd_apply_univ]; exact measure_lt_top _ _⟩
    rw [eq]
    exact weak_dual_ofReal_le_kinetic c
  have eLim : Tendsto (fun i ↦ ENNReal.ofReal (D (κs i))) l (𝓝 (ENNReal.ofReal (D κ))) :=
    (ENNReal.continuous_ofReal.tendsto (D κ)).comp dLim
  have step := liminf_le_liminf (f:=l) (Eventually.of_forall bound)
  rw [eLim.liminf_eq] at step
  have fin : E ≠ ⊤ := H
  have K := ENNReal.toReal_mono fin step
  rw [← eq]
  by_cases n : 0 ≤ D κ
  · rwa [ENNReal.toReal_ofReal n] at K
  · exact (le_of_not_ge n).trans ENNReal.toReal_nonneg

#print axioms finite_norm_bounds_sum
#print axioms kinetic_liminf_of_fiber_weak_convergence
end
end WassersteinHarmonicMapUniqueness
