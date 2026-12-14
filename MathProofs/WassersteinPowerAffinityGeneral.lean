import MathProofs.WassersteinPowerContinuity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Affinity with singular parts, expressed using any common dominating
measure. Symmetry is exact even when neither input is absolutely
continuous with respect to the other. -/
open MeasureTheory Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [MeasurableSpace X]

theorem cellAffinityMass_dominate {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ ν ρ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (ac : ν ≪ ρ) :
    cellAffinityMass β μ ν univ =
      ∫⁻ x, (μ.rnDeriv ρ x)^β * (ν.rnDeriv ρ x)^(1-β) ∂ρ := by
  have chain : ∀ᵐ x ∂ρ, ν.rnDeriv ρ x ≠ 0 →
      μ.rnDeriv ν x * ν.rnDeriv ρ x = μ.rnDeriv ρ x := by
    apply (ae_withDensity_iff (Measure.measurable_rnDeriv ν ρ)).mp
    rw [Measure.withDensity_rnDeriv_eq _ _ ac]
    exact Measure.rnDeriv_mul_rnDeriv' ac
  rw [cellAffinityMass,setLIntegral_univ,
    ← lintegral_rnDeriv_mul ac (((Measure.measurable_rnDeriv μ ν).pow_const β).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [chain] with x hx
  by_cases zero : ν.rnDeriv ρ x = 0
  · simp [zero,ENNReal.zero_rpow_of_pos (sub_pos.mpr hβ')]
  · rw [← hx zero,ENNReal.mul_rpow_of_nonneg _ _ hβ.le, mul_assoc,
      ← ENNReal.rpow_add_of_nonneg β (1-β) hβ.le (sub_nonneg.mpr hβ'.le),
      show β+(1-β)=1 by ring,ENNReal.rpow_one,mul_comm]

theorem cellAffinityReal_symm_general {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    cellAffinityReal β μ ν univ = cellAffinityReal (1-β) ν μ univ := by
  unfold cellAffinityReal
  rw [cellAffinityMass_dominate hβ hβ' μ ν (μ+ν) ((show ν ≤ μ+ν from Measure.le_add_left le_rfl).absolutelyContinuous)]
  rw [cellAffinityMass_dominate (sub_pos.mpr hβ') (by linarith : 1-β < 1)
    ν μ (μ+ν) ((show μ ≤ μ+ν from Measure.le_add_right le_rfl).absolutelyContinuous)]
  congr 1
  simp only [show 1-(1-β)=β by ring,mul_comm]

theorem cellAffinityReal_add_left_bounds {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ σ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure σ] [IsFiniteMeasure ν] :
    cellAffinityReal β μ ν univ ≤ cellAffinityReal β (μ+σ) ν univ ∧
    cellAffinityReal β (μ+σ) ν univ ≤ cellAffinityReal β μ ν univ + cellAffinityReal β σ ν univ := by
  simp only [cellAffinityReal_density_integral hβ hβ',setIntegral_univ]
  let f := realDensity μ ν
  let g := realDensity σ ν
  let r := realDensity (μ+σ) ν
  have eq : r =ᵐ[ν] f+g := by
    filter_upwards [Measure.rnDeriv_add' μ σ ν, Measure.rnDeriv_ne_top μ ν, Measure.rnDeriv_ne_top σ ν]
      with x hx hf hg
    change (μ+σ).rnDeriv ν x = μ.rnDeriv ν x + σ.rnDeriv ν x at hx
    change ((μ+σ).rnDeriv ν x).toReal = _ + _
    rw [hx,ENNReal.toReal_add hf hg]; rfl
  have i (ρ : Measure X) [IsFiniteMeasure ρ] :
      Integrable (fun x ↦ (realDensity ρ ν x)^β) ν :=
    integrable_power_nonneg hβ.le hβ'.le ν
      (integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (μ:=ρ) (ν:=ν)
        (s:=univ) (measure_ne_top _ _))) (fun _ ↦ ENNReal.toReal_nonneg)
  refine ⟨integral_mono_ae (i μ) (i (μ+σ)) ?_,?_⟩
  · filter_upwards [eq] with x hx
    change (f x)^β ≤ (r x)^β
    change r x = f x+g x at hx
    rw [hx]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg (le_add_of_nonneg_right ENNReal.toReal_nonneg) hβ.le
  · rw [← integral_add (i μ) (i σ)]
    apply integral_mono_ae (i (μ+σ)) ((i μ).add (i σ))
    filter_upwards [eq] with x hx
    change (r x)^β ≤ (f x)^β+(g x)^β
    change r x = f x+g x at hx
    rw [hx]
    exact Real.rpow_add_le_add_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg hβ.le hβ'.le

theorem cellAffinityReal_add_right_bounds {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ ν σ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure σ] :
    cellAffinityReal β μ ν univ ≤ cellAffinityReal β μ (ν+σ) univ ∧
    cellAffinityReal β μ (ν+σ) univ ≤ cellAffinityReal β μ ν univ + cellAffinityReal β μ σ univ := by
  simp_rw [cellAffinityReal_symm_general hβ hβ']
  exact cellAffinityReal_add_left_bounds (sub_pos.mpr hβ') (by linarith) ν σ μ

#print axioms cellAffinityMass_dominate
#print axioms cellAffinityReal_symm_general
#print axioms cellAffinityReal_add_left_bounds
#print axioms cellAffinityReal_add_right_bounds
end
end WassersteinHarmonicMapUniqueness
