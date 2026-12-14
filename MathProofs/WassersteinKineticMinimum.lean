import MathProofs.WassersteinWeakHilbertField

/-! Attainment of the actual original kinetic action in the finite phase-law
case, with equivalence-class uniqueness; no assumed metric energy identity. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} {Ω : Set (Coord d)} {μ : Kernel (Coord d) (Coord q)}

def fieldRepresentative (ρ : Measure (Phase d q)) (v : HilbertField ρ)
    (i : Fin d) (z : Phase d q) (j : Fin q) : ℝ := v (i,j) z

theorem fieldRepresentative_measurable (ρ : Measure (Phase d q))
    (v : HilbertField ρ) (i : Fin d) :
    AEStronglyMeasurable (fieldRepresentative ρ v i) ρ := by
  apply AEMeasurable.aestronglyMeasurable
  exact aemeasurable_pi_lambda _ (fun j ↦ (Lp.aestronglyMeasurable (v (i,j))).aemeasurable)

theorem l2_norm_sq_eq_integral (ρ : Measure (Phase d q)) (f : Lp ℝ 2 ρ) :
    ‖f‖ ^ 2 = ∫ z, f z ^ 2 ∂ρ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z ↦ by
    change inner ℝ (f z) (f z) = f z ^ 2
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

theorem hilbertField_norm_sq_eq_integral (ρ : Measure (Phase d q)) (v : HilbertField ρ) :
    ‖v‖ ^ 2 = ∫ z, ∑ i : Fin d, ∑ j : Fin q, (fieldRepresentative ρ v i z j) ^ 2 ∂ρ := by
  have hi (i : Fin d) (j : Fin q) : Integrable (fun z ↦ v (i,j) z ^ 2) ρ :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (v (i,j)))).mp (Lp.memLp _)
  unfold fieldRepresentative
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, integral_finset_sum _
    (fun i _ ↦ integrable_finset_sum _ (fun j _ ↦ hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ ↦ hi i j)]
  exact Finset.sum_congr rfl (fun j _ ↦ l2_norm_sq_eq_integral ρ (v (i,j)))

theorem kineticAction_fieldRepresentative (v : HilbertField (phaseMeasure Ω μ)) :
    kineticAction Ω μ (fieldRepresentative (phaseMeasure Ω μ) v) =
      ENNReal.ofReal ((1/2 : ℝ) * ‖v‖ ^ 2) := by
  let ρ := phaseMeasure Ω μ
  have hi (i : Fin d) (j : Fin q) : Integrable (fun z ↦ v (i,j) z ^ 2) ρ :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (v (i,j)))).mp (Lp.memLp _)
  have hs : Integrable (fun z ↦ ∑ i : Fin d, ∑ j : Fin q, (fieldRepresentative ρ v i z j) ^ 2) ρ :=
    integrable_finset_sum _ (fun i _ ↦ integrable_finset_sum _ (fun j _ ↦ hi i j))
  have hnon : 0 ≤ᵐ[ρ] (fun z ↦ ∑ i : Fin d, ∑ j : Fin q, (fieldRepresentative ρ v i z j) ^ 2) :=
    Eventually.of_forall (fun z ↦ Finset.sum_nonneg (fun i _ ↦
      Finset.sum_nonneg (fun j _ ↦ sq_nonneg _)))
  have hh : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
    norm_num
  rw [kineticAction, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2), hh,
    hilbertField_norm_sq_eq_integral, ofReal_integral_eq_lintegral_ofReal hs hnon]

theorem admissible_coordinate_memLp {v : Fin d → Phase d q → Coord q}
    (hv : AdmissibleVelocity Ω μ v) (i : Fin d) (j : Fin q) :
    MemLp (fun z ↦ v i z j) 2 (phaseMeasure Ω μ) := by
  let ρ := phaseMeasure Ω μ
  have hm : AEStronglyMeasurable (fun z ↦ v i z j) ρ :=
    (continuous_apply j).comp_aestronglyMeasurable (hv.1 i)
  have ht : (∫⁻ z, ENNReal.ofReal (∑ i : Fin d, ∑ j : Fin q, (v i z j)^2) ∂ρ) < ⊤ := by
    by_contra! h
    have hzero := (top_unique h)
    have HA := hv.2.1
    rw [kineticAction, hzero, ENNReal.mul_top (by norm_num)] at HA
    exact (lt_irrefl _ HA)
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable
    (hm.aemeasurable.pow_const _).aestronglyMeasurable
    (Eventually.of_forall (fun z ↦ sq_nonneg (v i z j)))).mp
  refine ((lintegral_mono (fun z ↦ ENNReal.ofReal_le_ofReal ?_)).trans_lt ht).ne
  exact (Finset.single_le_sum (fun k _ ↦ sq_nonneg (v i z k)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg (fun l _ ↦ sq_nonneg (v k z l)))
      (Finset.mem_univ i))

def packAdmissibleField {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω μ v) :
    HilbertField (phaseMeasure Ω μ) :=
  WithLp.toLp 2 (fun k ↦ (admissible_coordinate_memLp hv k.1 k.2).toLp fun z ↦ v k.1 z k.2)

theorem packAdmissibleField_ae {v : Fin d → Phase d q → Coord q}
    (hv : AdmissibleVelocity Ω μ v) :
    ∀ᵐ z ∂phaseMeasure Ω μ, ∀ i,
      fieldRepresentative (phaseMeasure Ω μ) (packAdmissibleField hv) i z = v i z := by
  have H (i : Fin d) (j : Fin q) :
      ∀ᵐ z ∂phaseMeasure Ω μ, fieldRepresentative (phaseMeasure Ω μ) (packAdmissibleField hv) i z j =
        v i z j := (admissible_coordinate_memLp hv i j).coeFn_toLp
  filter_upwards [eventually_all.mpr (fun i ↦ eventually_all.mpr (H i))] with z hz
  exact fun i ↦ funext (hz i)

theorem kineticAction_congr_fields {v w : Fin d → Phase d q → Coord q}
    (h : ∀ᵐ z ∂phaseMeasure Ω μ, ∀ i, v i z = w i z) :
    kineticAction Ω μ v = kineticAction Ω μ w := by
  unfold kineticAction
  congr 1
  apply lintegral_congr_ae
  filter_upwards [h] with z hz
  simp_rw [hz]

variable [IsFiniteMeasure (phaseMeasure Ω μ)]

theorem fieldRepresentative_admissible_iff (v : HilbertField (phaseMeasure Ω μ)) :
    AdmissibleVelocity Ω μ (fieldRepresentative (phaseMeasure Ω μ) v) ↔
      v ∈ affineTests (weakFieldOperator (Ω := Ω) (phaseMeasure Ω μ))
        (weakFieldRhs (phaseMeasure Ω μ)) := by
  constructor
  · intro h t
    exact (weakFieldEquation_iff (phaseMeasure Ω μ) t v).mpr
      (h.2.2 t.i t.ψ t.smooth t.compact t.in_source)
  · intro h
    refine ⟨fieldRepresentative_measurable _ v,?_,?_⟩
    · rw [kineticAction_fieldRepresentative]
      exact ENNReal.ofReal_lt_top
    · intro i ψ hp hc hsrc
      let t : WeakTest Ω q := ⟨i,ψ,hp,hc,hsrc⟩
      exact (weakFieldEquation_iff (phaseMeasure Ω μ) t v).mp (h t)

theorem packAdmissibleField_mem_tests {v : Fin d → Phase d q → Coord q}
    (hv : AdmissibleVelocity Ω μ v) :
    packAdmissibleField hv ∈ affineTests (weakFieldOperator (Ω := Ω) (phaseMeasure Ω μ))
      (weakFieldRhs (phaseMeasure Ω μ)) := by
  apply (fieldRepresentative_admissible_iff _).mp
  refine ⟨fieldRepresentative_measurable _ _,?_,?_⟩
  · rw [kineticAction_fieldRepresentative]
    exact ENNReal.ofReal_lt_top
  · intro i ψ hp hc hsrc
    rw [← hv.2.2 i ψ hp hc hsrc]
    apply integral_congr_ae
    filter_upwards [packAdmissibleField_ae hv] with z hz
    rw [hz i]

theorem kineticAction_has_minimizer
    (h : dirichletEnergy Ω μ < ⊤) :
    ∃ v : Fin d → Phase d q → Coord q, AdmissibleVelocity Ω μ v ∧
      dirichletEnergy Ω μ = kineticAction Ω μ v ∧
      ∀ w, AdmissibleVelocity Ω μ w → kineticAction Ω μ w = dirichletEnergy Ω μ →
        ∀ᵐ z ∂phaseMeasure Ω μ, ∀ i, w i z = v i z := by
  obtain ⟨v₀,hv₀⟩ := dirichletEnergy_finite_iff.mp h
  obtain ⟨V,⟨hV,hmin⟩,huniq⟩ :=
    weakHilbertField_has_unique_minimum (Ω := Ω) (phaseMeasure Ω μ)
      ⟨packAdmissibleField hv₀,packAdmissibleField_mem_tests hv₀⟩
  let v := fieldRepresentative (phaseMeasure Ω μ) V
  have hv : AdmissibleVelocity Ω μ v := (fieldRepresentative_admissible_iff _).mpr hV
  have hE : dirichletEnergy Ω μ = kineticAction Ω μ v := by
    apply le_antisymm (dirichletEnergy_le_action hv)
    unfold dirichletEnergy
    apply le_iInf
    intro w
    have H := hmin (packAdmissibleField w.2) (packAdmissibleField_mem_tests w.2)
    rw [show kineticAction Ω μ w.1 =
      kineticAction Ω μ (fieldRepresentative _ (packAdmissibleField w.2)) from
        (kineticAction_congr_fields (packAdmissibleField_ae w.2)).symm,
      show v = fieldRepresentative _ V from rfl, kineticAction_fieldRepresentative,
      kineticAction_fieldRepresentative]
    exact ENNReal.ofReal_le_ofReal H
  refine ⟨v,hv,hE,?_⟩
  intro w hw hew
  let W := packAdmissibleField hw
  have hp := packAdmissibleField_mem_tests hw
  have hWest : (1/2 : ℝ) * ‖W‖ ^ 2 = (1/2 : ℝ) * ‖V‖ ^ 2 := by
    have he := calc
      ENNReal.ofReal ((1/2 : ℝ) * ‖W‖ ^ 2) =
        kineticAction Ω μ (fieldRepresentative _ W) := (kineticAction_fieldRepresentative W).symm
      _ = kineticAction Ω μ w := kineticAction_congr_fields (packAdmissibleField_ae hw)
      _ = dirichletEnergy Ω μ := hew
      _ = kineticAction Ω μ v := hE
      _ = ENNReal.ofReal ((1/2 : ℝ) * ‖V‖ ^ 2) := kineticAction_fieldRepresentative V
    have hvn : 0 ≤ (1/2 : ℝ) * ‖V‖ ^ 2 := by positivity
    have hwn : 0 ≤ (1/2 : ℝ) * ‖W‖ ^ 2 := by positivity
    simpa only [ENNReal.toReal_ofReal hvn,ENNReal.toReal_ofReal hwn] using
      congrArg ENNReal.toReal he
  have heWV : W = V := huniq W ⟨hp,fun Z hZ ↦ hWest.le.trans (hmin Z hZ)⟩
  filter_upwards [packAdmissibleField_ae hw] with z hz
  intro i
  have hi : fieldRepresentative _ W i z = w i z := hz i
  rw [heWV] at hi
  exact hi.symm

theorem kineticAction_has_minimizer_markov (Ω : Set (Coord d))
    (μ : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] (hΩ : volume Ω < ⊤)
    (h : dirichletEnergy Ω μ < ⊤) :
    ∃ v : Fin d → Phase d q → Coord q, AdmissibleVelocity Ω μ v ∧
      dirichletEnergy Ω μ = kineticAction Ω μ v ∧
      ∀ w, AdmissibleVelocity Ω μ w → kineticAction Ω μ w = dirichletEnergy Ω μ →
        ∀ᵐ z ∂phaseMeasure Ω μ, ∀ i, w i z = v i z := by
  haveI : IsFiniteMeasure ((volume : Measure (Coord d)).restrict Ω) := ⟨by
    rwa [Measure.restrict_apply_univ]⟩
  haveI : IsFiniteMeasure (phaseMeasure Ω μ) := ⟨by
    rw [phaseMeasure,Measure.compProd_apply_univ]
    exact measure_lt_top _ _⟩
  exact kineticAction_has_minimizer h

#print axioms kineticAction_has_minimizer_markov
#print axioms kineticAction_has_minimizer

end
end WassersteinHarmonicMapUniqueness
