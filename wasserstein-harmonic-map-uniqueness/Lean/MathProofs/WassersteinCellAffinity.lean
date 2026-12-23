import MathProofs.WassersteinHarmonicMapUniqueness
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! The trace affinity estimate on actual finite measures, retaining singular
mass via the upper bound on the Radon–Nikodym part. -/
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [MeasurableSpace X]

def cellAffinityMass (β : ℝ) (μ ν : Measure X) (C : Set X) : ℝ≥0∞ :=
  ∫⁻ x in C, (μ.rnDeriv ν x) ^ β ∂ν

theorem cellAffinityMass_le {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ ν : Measure X) (C : Set X) :
    cellAffinityMass β μ ν C ≤ (μ C) ^ β * (ν C) ^ (1-β) := by
  let f : X → ℝ≥0∞ := fun x ↦ (μ.rnDeriv ν x) ^ β
  have hconj := Real.HolderConjugate.inv_one_sub_inv hβ hβ'
  have hf : AEMeasurable f (ν.restrict C) :=
    ((Measure.measurable_rnDeriv μ ν).pow_const β).aemeasurable
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.restrict C) hconj hf
    (g := fun _ ↦ 1) aemeasurable_const
  have he : ∀ x, f x ^ β⁻¹ = μ.rnDeriv ν x := fun x ↦ by
    dsimp [f]
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hβ.ne', ENNReal.rpow_one]
  simp only [Pi.mul_apply,mul_one,he,ENNReal.one_rpow,one_div,inv_inv,setLIntegral_const,one_mul] at h
  exact h.trans (mul_le_mul_right' (ENNReal.rpow_le_rpow (Measure.setLIntegral_rnDeriv_le C) hβ.le) _)

def cellAffinityReal (β : ℝ) (μ ν : Measure X) (C : Set X) : ℝ :=
  (cellAffinityMass β μ ν C).toReal

def cellWeight (β : ℝ) (μ ν : Measure X) (C : Set X) : ℝ :=
  (μ.real C) ^ β * (ν.real C) ^ (1-β)

def cellDeficit (β : ℝ) (μ ν : Measure X) (C : Set X) : ℝ :=
  cellWeight β μ ν C - cellAffinityReal β μ ν C

theorem cellAffinityMass_finite {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (C : Set X) :
    cellAffinityMass β μ ν C ≠ ⊤ := by
  have H := cellAffinityMass_le hβ hβ' μ ν C
  exact (H.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hβ.le (measure_ne_top _ _))
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hβ'.le) (measure_ne_top _ _)))).ne

theorem cellAffinityReal_le {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (C : Set X) :
    cellAffinityReal β μ ν C ≤ cellWeight β μ ν C := by
  have hb : (μ C)^β * (ν C)^(1-β) ≠ ⊤ := (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hβ.le (measure_ne_top _ _))
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hβ'.le) (measure_ne_top _ _))).ne
  simpa only [cellAffinityReal,cellWeight,MeasureTheory.measureReal_def, ENNReal.toReal_mul,
    ENNReal.toReal_rpow] using ENNReal.toReal_mono hb (cellAffinityMass_le hβ hβ' μ ν C)

theorem cellDeficit_nonneg {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (C : Set X) :
    0 ≤ cellDeficit β μ ν C := sub_nonneg.mpr (cellAffinityReal_le hβ hβ' μ ν C)

theorem cellAffinityReal_split {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C B : Set X}
    (hBC : B ⊆ C) (hB : MeasurableSet B) :
    cellAffinityReal β μ ν C = cellAffinityReal β μ ν (C \ B)+cellAffinityReal β μ ν B := by
  have hu : (C \ B) ∪ B = C := diff_union_of_subset hBC
  have hd : Disjoint (C \ B) B := disjoint_sdiff_left
  unfold cellAffinityReal
  rw [show cellAffinityMass β μ ν C = cellAffinityMass β μ ν (C \ B)+cellAffinityMass β μ ν B by
    unfold cellAffinityMass
    conv_lhs => rw [← hu,lintegral_union hB hd],
    ENNReal.toReal_add (cellAffinityMass_finite hβ hβ' μ ν _) (cellAffinityMass_finite hβ hβ' μ ν _)]

theorem normalized_cell_affinity_bound {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {C B : Set X} (hBC : B ⊆ C) (hB : MeasurableSet B)
    (hp : 0 < μ.real C) (hq : 0 < ν.real C) :
    cellAffinityReal β μ ν C ≤ cellWeight β μ ν C *
      bernoulliAffinity β (μ.real B/μ.real C,ν.real B/ν.real C) := by
  have hμb : μ.real B ≤ μ.real C := measureReal_mono hBC
  have hνb : ν.real B ≤ ν.real C := measureReal_mono hBC
  have factor (a m e : ℝ) (ha : 0 ≤ a) (hm : 0 < m) :
      m^e * (a/m)^e = a^e := by
    rw [← Real.mul_rpow hm.le (div_nonneg ha hm.le), show m * (a/m) = a by field_simp [hm.ne']]
  have hd (σ : Measure X) [IsFiniteMeasure σ] (hσ : 0 < σ.real C) :
      1 - σ.real B/σ.real C = (σ.real (C \ B))/σ.real C := by
    rw [measureReal_diff hBC hB]
    field_simp [hσ.ne']
  calc
    _ = cellAffinityReal β μ ν (C \ B)+cellAffinityReal β μ ν B :=
      cellAffinityReal_split hβ hβ' μ ν hBC hB
    _ ≤ cellWeight β μ ν (C \ B)+cellWeight β μ ν B :=
      add_le_add (cellAffinityReal_le hβ hβ' μ ν _) (cellAffinityReal_le hβ hβ' μ ν _)
    _ = _ := by
      unfold cellWeight bernoulliAffinity
      dsimp only
      rw [hd μ hp,hd ν hq]
      calc
        _ = (μ.real C ^ β * (μ.real (C \ B)/μ.real C)^β) *
            (ν.real C ^ (1-β) * (ν.real (C \ B)/ν.real C)^(1-β)) +
            (μ.real C ^ β * (μ.real B/μ.real C)^β) *
            (ν.real C ^ (1-β) * (ν.real B/ν.real C)^(1-β)) := by
          simp only [factor _ _ _ measureReal_nonneg hp, factor _ _ _ measureReal_nonneg hq]
        _ = _ := by ring

theorem cell_deficit_detects_normalized_tv {β η : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (hη : 0 < η) :
    ∃ c > 0, ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
        (C B : Set X), B ⊆ C → MeasurableSet B → 0 < μ.real C → 0 < ν.real C →
        η ≤ |μ.real B/μ.real C-ν.real B/ν.real C| →
        c*cellWeight β μ ν C ≤ cellDeficit β μ ν C := by
  obtain ⟨c,hc,hgap⟩ := bernoulliAffinity_uniform_gap hβ hβ' hη
  refine ⟨c,hc,?_⟩
  intro μ ν _ _ C B hBC hB hp hq hsep
  have h1 : μ.real B/μ.real C ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg measureReal_nonneg hp.le,(div_le_one hp).2 (measureReal_mono hBC)⟩
  have h2 : ν.real B/ν.real C ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg measureReal_nonneg hq.le,(div_le_one hq).2 (measureReal_mono hBC)⟩
  have hwt : 0 ≤ cellWeight β μ ν C := mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hq.le _)
  have hav := (normalized_cell_affinity_bound hβ hβ' μ ν hBC hB hp hq).trans
    (mul_le_mul_of_nonneg_left (hgap _ h1 h2 hsep) hwt)
  unfold cellDeficit
  linarith

#print axioms normalized_cell_affinity_bound
#print axioms cell_deficit_detects_normalized_tv

end
end WassersteinHarmonicMapUniqueness
