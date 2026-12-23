import MathProofs.WassersteinRMSProjectedEnergy
import MathProofs.WassersteinAntipodalScalarMinimum
import MathProofs.WassersteinLocalClassicalGradient
import MathProofs.WassersteinAntipodalAction

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1000000

theorem rmsKineticGradient_measurable {d q : ℕ} (κ : Kernel (Coord d) (Coord q))
    [IsMarkovKernel κ] {v : Fin d → Phase d q → Coord q} (mv : ∀ i, Measurable (v i))
    (i : Fin d) (j : Fin q) : Measurable (rmsKineticGradient κ v i j) := by
  have mj : Measurable (fun y : Coord q ↦ y j) := measurable_pi_apply j
  have V := mj.comp (mv i)
  have N : Measurable (fun x ↦ ∫ y, y j * v i (x,y) j ∂κ x) :=
    (StronglyMeasurable.integral_kernel_prod_right (κ:=κ) (f:=fun x y ↦ y j*v i (x,y) j)
      ((mj.comp measurable_snd).mul V).stronglyMeasurable).measurable
  have D : Measurable (fun x ↦ ∫ y, (y j)^2 ∂κ x) :=
    (StronglyMeasurable.integral_kernel_prod_right (κ:=κ) (f:=fun (_ : Coord d) y ↦ (y j)^2)
      ((mj.comp measurable_snd).pow_const 2).stronglyMeasurable).measurable
  exact N.div D.sqrt

/-- A locally C¹ coordinate RMS projection has its classical Dirichlet
integral bounded by the original kinetic minimum. No trace assumption is used. -/
theorem kinetic_ge_classical_rms {d q : ℕ} {Ω : Set (Coord d)}
    (oΩ : IsOpen Ω) (fin : volume Ω < ⊤)
    (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ]
    {S : Set (Coord q)} (hS : IsCompact S) (support : ∀ x, κ x Sᶜ = 0)
    {a : Coord d → Coord q} (ha : ContDiffOn ℝ 1 a Ω)
    (hR : ∀ x j, coordinateRMS (κ x) j = a x j) :
    (1/2:ℝ≥0∞) * (∫⁻ x in Ω, ENNReal.ofReal (atomPathDensity a x)) ≤ dirichletEnergy Ω κ := by
  unfold dirichletEnergy
  apply le_iInf
  rintro ⟨v,hv⟩
  let u (i : Fin d) := (hv.1 i).mk (v i)
  have m (i : Fin d) : Measurable (u i) := (hv.1 i).stronglyMeasurable_mk.measurable
  have ae : ∀ᵐ p ∂phaseMeasure Ω κ, ∀ i, v i p = u i p :=
    ae_all_iff.mpr fun i ↦ (hv.1 i).ae_eq_mk
  let G := rmsKineticGradient κ u
  haveI : IsFiniteMeasure ((volume : Measure (Coord d)).restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact fin⟩
  obtain ⟨W,I,Q⟩ := kinetic_coordinateRMS_full_projected_energy oΩ fin
    (admissibleVelocity_congr hv ae) m hS support
  let A (i : Fin d) (j : Fin q) (x : Coord d) := fderiv ℝ a x (Pi.single i 1) j
  have Eq (i : Fin d) (j : Fin q) : A i j =ᵐ[(volume : Measure (Coord d)).restrict Ω] G i j := by
    have gi : Integrable (G i j) (volume.restrict Ω) :=
      ((memLp_two_iff_integrable_sq (rmsKineticGradient_measurable κ m i j).aestronglyMeasurable).mpr
        (I i j)).integrable (by norm_num)
    have E := weakDirectionalDerivative_eq_local_classical_of_integrableOn oΩ
      ((contDiffOn_pi.mp ha) j) (ae_of_all _ fun x ↦ (hR x j).symm) gi (Pi.single i 1) (W i j)
    filter_upwards [E,ae_restrict_mem oΩ.measurableSet] with x ex hx
    have D (k : Fin q) : DifferentiableAt ℝ (fun y ↦ a y k) x :=
      (((contDiffOn_pi.mp ha) k x hx).contDiffAt (oΩ.mem_nhds hx)).differentiableAt le_rfl
    change (fderiv ℝ a x) (Pi.single i 1) j = _
    rw [fderiv_pi D]
    exact ex
  have Ie (i : Fin d) (j : Fin q) :
      Integrable (fun x ↦ (A i j x)^2) (volume.restrict Ω) :=
    (I i j).congr ((Eq i j).mono fun x h ↦ congrArg (· ^ (2:ℕ)) h.symm)
  have Ia : Integrable (atomPathDensity a) (volume.restrict Ω) :=
    integrable_finset_sum _ fun i _ ↦ integrable_finset_sum _ fun j _ ↦ Ie i j
  have eq : (∫ x in Ω,atomPathDensity a x) = ∑ i : Fin d, ∑ j : Fin q, ∫ x in Ω,(G i j x)^2 := by
    unfold atomPathDensity
    simp only [← show ∀ x i j, A i j x = fderiv ℝ a x (Pi.single i 1) j from fun _ _ _ ↦ rfl]
    rw [integral_finset_sum _ (fun i _ ↦ integrable_finset_sum _ fun j _ ↦ Ie i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ ↦ Ie i j)]
    apply Finset.sum_congr rfl
    intro j _
    exact integral_congr_ae ((Eq i j).mono fun x e ↦ congrArg (· ^ (2:ℕ)) e)
  rw [← ofReal_integral_eq_lintegral_ofReal Ia (ae_of_all _ (by
      intro x; unfold atomPathDensity; positivity)), eq]
  have E : ENNReal.ofReal (1/2 : ℝ) = 1/2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← E,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  exact Q.trans_eq (kineticAction_congr_fields ae).symm

#print axioms rmsKineticGradient_measurable
#print axioms kinetic_ge_classical_rms
end
end WassersteinHarmonicMapUniqueness
