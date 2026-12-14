import MathProofs.WassersteinPhaseMixture

/-! Linearity of the weak continuity equations for the actual mixed phase
measure and its RN-weighted flux, with integrability of every tested flux. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}

theorem originalWeakIntegrable {Ω : Set (Coord d)} {μ : Kernel (Coord d) (Coord q)}
    [IsFiniteMeasure (phaseMeasure Ω μ)] (t : WeakTest Ω q)
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω μ v) :
    Integrable (fun z ↦ fderiv ℝ t.ψ z (Pi.single t.i 1, 0) +
      fderiv ℝ t.ψ z (0,v t.i z)) (phaseMeasure Ω μ) := by
  let ρ := phaseMeasure Ω μ
  have hx := (directionalTest_memLp ρ t.ψ t.smooth t.compact
    (Pi.single t.i 1, 0)).integrable (by norm_num)
  have hy (j : Fin q) : Integrable (fun z ↦ fderiv ℝ t.ψ z (0,Pi.single j 1) * v t.i z j) ρ := by
    have h := directional_test_times_L2_integrable ρ t.ψ t.smooth t.compact (0,Pi.single j 1)
      (packAdmissibleField hv (t.i,j))
    refine h.congr ?_
    filter_upwards [packAdmissibleField_ae hv] with z hz
    rw [← hz t.i]
    rfl
  have ht := integrable_finset_sum Finset.univ (fun j _ ↦ hy j)
  exact (hx.add ht).congr (Eventually.of_forall (fun z ↦ by
    simp only [Pi.add_apply, apply_target_fderiv_as_coordinate_sum t.ψ z (v t.i z)]))

def jointBarycentricVelocity (a b : Measure (Phase d q))
    (v w : Fin d → Phase d q → Coord q) (i : Fin d) (z : Phase d q) (j : Fin q) :=
  mixVelocity a b (fun s ↦ v i s j) (fun s ↦ w i s j) z

theorem jointBarycentricVelocity_measurable (a b : Measure (Phase d q))
    {v w : Fin d → Phase d q → Coord q} (hv : ∀ i, Measurable (v i))
    (hw : ∀ i, Measurable (w i)) (i : Fin d) :
    Measurable (jointBarycentricVelocity a b v w i) := by
  apply measurable_pi_lambda
  intro j
  have h : Measurable (mixWeight a b) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  exact (h.mul ((measurable_pi_apply j).comp (hv i))).add
    ((measurable_const.sub h).mul ((measurable_pi_apply j).comp (hw i)))

theorem jointBarycentricVelocity_weak {Ω : Set (Coord d)} (t : WeakTest Ω q)
    (a b : Measure (Phase d q)) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (v w : Fin d → Phase d q → Coord q)
    (hA : Integrable (fun z ↦ fderiv ℝ t.ψ z (Pi.single t.i 1, 0) +
      fderiv ℝ t.ψ z (0,v t.i z)) a)
    (hB : Integrable (fun z ↦ fderiv ℝ t.ψ z (Pi.single t.i 1, 0) +
      fderiv ℝ t.ψ z (0,w t.i z)) b) :
    (∫ z, fderiv ℝ t.ψ z (Pi.single t.i 1, 0) +
      fderiv ℝ t.ψ z (0,jointBarycentricVelocity a b v w t.i z) ∂(a+b)) =
      (∫ z, fderiv ℝ t.ψ z (Pi.single t.i 1, 0) + fderiv ℝ t.ψ z (0,v t.i z) ∂a) +
      (∫ z, fderiv ℝ t.ψ z (Pi.single t.i 1, 0) + fderiv ℝ t.ψ z (0,w t.i z) ∂b) := by
  have h1 := mixWeight_integral a b hA
  have h2 := mixCompl_integral a b hB
  have hpnt (z : Phase d q) :
      fderiv ℝ t.ψ z (Pi.single t.i 1, 0) +
        fderiv ℝ t.ψ z (0,jointBarycentricVelocity a b v w t.i z) =
      mixWeight a b z * (fderiv ℝ t.ψ z (Pi.single t.i 1, 0) + fderiv ℝ t.ψ z (0,v t.i z)) +
      (1 - mixWeight a b z) * (fderiv ℝ t.ψ z (Pi.single t.i 1, 0) + fderiv ℝ t.ψ z (0,w t.i z)) := by
    let C := fderiv ℝ t.ψ z
    let p := mixWeight a b z
    have hvect : ((0,jointBarycentricVelocity a b v w t.i z) : Phase d q) =
        p • ((0,v t.i z) : Phase d q) + (1-p) • ((0,w t.i z) : Phase d q) := by
      apply Prod.ext
      · simp
      · funext j
        rfl
    change C (Pi.single t.i 1, 0) + C (0,jointBarycentricVelocity a b v w t.i z) =
      p * (C (Pi.single t.i 1, 0) + C (0,v t.i z)) +
        (1-p) * (C (Pi.single t.i 1, 0) + C (0,w t.i z))
    rw [hvect,map_add,map_smul,map_smul]
    simp only [smul_eq_mul]
    ring
  exact (integral_congr_ae (Eventually.of_forall hpnt)).trans
    ((integral_add h1.1 h2.1).trans (congrArg₂ (·+·) h1.2 h2.2))

#print axioms jointBarycentricVelocity_weak
end
end WassersteinHarmonicMapUniqueness
