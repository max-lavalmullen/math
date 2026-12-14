import MathProofs.WassersteinMixtureWeakFlux

/-! Exact kinetic convexity defect for the original squared coordinate action. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}

def realKinetic (ρ : Measure (Phase d q)) (v : Fin d → Phase d q → Coord q) :=
  (1/2 : ℝ) * ∑ i : Fin d, ∑ j : Fin q, ∫ z, (v i z j)^2 ∂ρ

theorem action_eq_realKinetic {Ω : Set (Coord d)} {μ : Kernel (Coord d) (Coord q)}
    {v : Fin d → Phase d q → Coord q}
    (hv : ∀ i j, Integrable (fun z ↦ (v i z j)^2) (phaseMeasure Ω μ)) :
    kineticAction Ω μ v = ENNReal.ofReal (realKinetic (phaseMeasure Ω μ) v) := by
  have hnon : 0 ≤ᵐ[phaseMeasure Ω μ] (fun z ↦ ∑ i : Fin d, ∑ j : Fin q, (v i z j)^2) :=
    Eventually.of_forall (fun z ↦ Finset.sum_nonneg (fun i _ ↦
      Finset.sum_nonneg (fun j _ ↦ sq_nonneg _)))
  have hi := integrable_finset_sum Finset.univ (fun i _ ↦ integrable_finset_sum Finset.univ (fun j _ ↦ hv i j))
  unfold kineticAction realKinetic
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnon, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  have hh : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]; norm_num
  rw [hh, integral_finset_sum _ (fun i _ ↦ integrable_finset_sum _ (fun j _ ↦ hv i j))]
  congr 3
  funext i
  exact integral_finset_sum _ (fun j _ ↦ hv i j)

theorem realKinetic_nonneg (ρ : Measure (Phase d q)) (v : Fin d → Phase d q → Coord q) :
    0 ≤ realKinetic ρ v :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦
    integral_nonneg (fun z ↦ sq_nonneg (v i z j)))))

theorem realKinetic_half (ρ : Measure (Phase d q)) (v : Fin d → Phase d q → Coord q) :
    realKinetic (halfLaw ρ) v = realKinetic ρ v / 2 := by
  unfold realKinetic halfLaw
  simp only [integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul,
    ← Finset.mul_sum, ENNReal.toReal_ofNat]
  ring

def fluxDefect (a b : Measure (Phase d q)) (v w : Fin d → Phase d q → Coord q) :=
  fun (i : Fin d) (j : Fin q) ↦
    ∫ z, mixWeight a b z * (1 - mixWeight a b z) * (v i z j - w i z j)^2 ∂(a+b)

theorem fluxDefect_nonneg (a b : Measure (Phase d q)) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (v w : Fin d → Phase d q → Coord q) (i : Fin d) (j : Fin q) :
    0 ≤ fluxDefect a b v w i j := by
  apply integral_nonneg_of_ae
  filter_upwards [mixWeight_bounds a b] with z hz
  exact mul_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hz.2)) (sq_nonneg _)

theorem realKinetic_barycentric (a b : Measure (Phase d q)) [IsFiniteMeasure a] [IsFiniteMeasure b]
    {v w : Fin d → Phase d q → Coord q} (hv : ∀ i, Measurable (v i))
    (hw : ∀ i, Measurable (w i))
    (hV : ∀ i j, Integrable (fun z ↦ (v i z j)^2) a)
    (hW : ∀ i j, Integrable (fun z ↦ (w i z j)^2) b) :
    (∀ i j, Integrable (fun z ↦ (jointBarycentricVelocity a b v w i z j)^2) (a+b)) ∧
    realKinetic (a+b) (jointBarycentricVelocity a b v w) +
      (1/2 : ℝ) * ∑ i : Fin d, ∑ j : Fin q, fluxDefect a b v w i j =
      realKinetic a v + realKinetic b w := by
  let H (i : Fin d) (j : Fin q) := mixVariance a b ((measurable_pi_apply j).comp (hv i))
      ((measurable_pi_apply j).comp (hw i)) (hV i j) (hW i j)
  refine ⟨fun i j ↦ (H i j).1, ?_⟩
  simp only [realKinetic, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ (H i j).2.2))

theorem barycentric_agreement_of_action_eq (a b : Measure (Phase d q))
    [IsFiniteMeasure a] [IsFiniteMeasure b]
    {v w : Fin d → Phase d q → Coord q} (hv : ∀ i, Measurable (v i))
    (hw : ∀ i, Measurable (w i))
    (hV : ∀ i j, Integrable (fun z ↦ (v i z j)^2) a)
    (hW : ∀ i j, Integrable (fun z ↦ (w i z j)^2) b)
    (he : realKinetic (a+b) (jointBarycentricVelocity a b v w) = realKinetic a v + realKinetic b w) :
    (∀ᵐ z ∂a, ∀ i, jointBarycentricVelocity a b v w i z = v i z) ∧
      (∀ᵐ z ∂b, ∀ i, jointBarycentricVelocity a b v w i z = w i z) := by
  classical
  have hsum0 : (∑ i : Fin d, ∑ j : Fin q, fluxDefect a b v w i j) = 0 := by
    linarith [(realKinetic_barycentric a b hv hw hV hW).2]
  have hd (i : Fin d) (j : Fin q) : fluxDefect a b v w i j = 0 := by
    apply le_antisymm _ (fluxDefect_nonneg a b v w i j)
    rw [← hsum0]
    exact (Finset.single_le_sum (fun k _ ↦ fluxDefect_nonneg a b v w i k)
        (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg (fun l _ ↦
        fluxDefect_nonneg a b v w k l)) (Finset.mem_univ i))
  have H (i : Fin d) (j : Fin q) :=
    agreement_of_zero_mixVariance a b ((measurable_pi_apply j).comp (hv i))
      ((measurable_pi_apply j).comp (hw i)) (hV i j) (hW i j) (by
        have hh := (mixVariance a b ((measurable_pi_apply j).comp (hv i))
          ((measurable_pi_apply j).comp (hw i)) (hV i j) (hW i j)).2.2
        have hz := hd i j
        unfold fluxDefect at hz
        simp only [Function.comp_apply] at hh
        simpa only [hz, add_zero] using hh)
  constructor
  · filter_upwards [eventually_all.mpr (fun i ↦ eventually_all.mpr (fun j ↦ (H i j).1))] with z hz
    exact fun i ↦ funext (hz i)
  · filter_upwards [eventually_all.mpr (fun i ↦ eventually_all.mpr (fun j ↦ (H i j).2))] with z hz
    exact fun i ↦ funext (hz i)

#print axioms action_eq_realKinetic
#print axioms barycentric_agreement_of_action_eq
end
end WassersteinHarmonicMapUniqueness
