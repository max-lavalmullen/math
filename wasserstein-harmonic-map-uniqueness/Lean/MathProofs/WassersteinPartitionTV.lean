import MathProofs.WassersteinCellAffinity

/-! Quantitative comparison of a finite measure with its cell uniformization,
including singular mass. All inequalities hold for each measurable test set,
so no attainment of the total variation supremum is required. -/
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X J : Type*} [MeasurableSpace X] [Fintype J]

def uniformizedMass (μ ν : Measure X) (C : J → Set X) (A : Set X) : ℝ :=
  ∑ j, (μ.real (C j)) * (ν.real (A ∩ C j)/ν.real (C j))

def highCellMass (μ ν : Measure X) (C : J → Set X) (M : ℝ) : ℝ :=
  ∑ j, if μ.real (C j) ≤ M*ν.real (C j) then 0 else μ.real (C j)

theorem cellWeight_times_density {β : ℝ}
    (μ ν : Measure X) (C : Set X) (hp : 0 < μ.real C) (hq : 0 < ν.real C) :
    (μ.real C/ν.real C)^(1-β)*cellWeight β μ ν C = μ.real C := by
  unfold cellWeight
  rw [Real.div_rpow hp.le hq.le]
  calc
    _ = (μ.real C)^(1-β)*(μ.real C)^β := by
      field_simp [Real.rpow_pos_of_pos hq (1-β) |>.ne']
      ring
    _ = _ := by rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]

theorem quantitative_partition_uniformization {β η : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (hη : 0 < η) :
    ∃ c > 0, ∀ (K : Type) [Fintype K] (μ ν : Measure X) [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
      (C : K → Set X) (hcover : ⋃ j, C j = univ)
      (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
      (hM : ∀ j, MeasurableSet (C j)) (hvol : ∀ j, 0 < ν.real (C j))
      (M : ℝ), 0 < M → ∀ A, MeasurableSet A →
      |μ.real A-uniformizedMass μ ν C A| ≤
        η + M^(1-β) * (∑ j, cellDeficit β μ ν (C j))/c + highCellMass μ ν C M := by
  classical
  obtain ⟨c,hc,hgap⟩ := cell_deficit_detects_normalized_tv (X:=X) hβ hβ' hη
  refine ⟨c,hc,?_⟩
  intro J _ μ ν _ _ C hcover hdisj hMeas hvol M hM A hA
  let p (j : J) := μ.real (C j)
  let v (j : J) := ν.real (C j)
  let b (j : J) := μ.real (A ∩ C j)
  let z (j : J) := ν.real (A ∩ C j)/v j
  let D (j : J) := cellDeficit β μ ν (C j)
  have hD (j) : 0 ≤ D j := cellDeficit_nonneg hβ hβ' μ ν (C j)
  have hparts (B : Set X) (hB : MeasurableSet B) :
      μ.real B = ∑ j, μ.real (B ∩ C j) := by
    have hu : (⋃ j, B ∩ C j) = B := by rw [← inter_iUnion,hcover,inter_univ]
    conv_lhs => rw [← hu]
    apply measureReal_iUnion_fintype
    · intro i j hij
      exact (hdisj hij).mono inter_subset_right inter_subset_right
    · exact fun j ↦ hB.inter (hMeas j)
    · exact fun _ ↦ measure_ne_top _ _
  have hp1 : ∑ j, p j = 1 := by simpa [p] using (hparts univ MeasurableSet.univ).symm
  have hdiff (j : J) :
      |b j-p j*z j| ≤ η*p j + M^(1-β)*D j/c + (if p j ≤ M*v j then 0 else p j) := by
    have hp₀ : 0 ≤ p j := measureReal_nonneg
    have hbj : b j ∈ Icc (0:ℝ) (p j) :=
      ⟨measureReal_nonneg,measureReal_mono inter_subset_right⟩
    have hzj : z j ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg measureReal_nonneg (hvol j).le,
        (div_le_one (hvol j)).mpr (measureReal_mono inter_subset_right)⟩
    have hg₀ : 0 ≤ M^(1-β)*D j/c :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg hM.le _) (hD j)) hc.le
    by_cases hgood : p j ≤ M*v j
    · rw [if_pos hgood,add_zero]
      rcases hp₀.eq_or_lt with hzero | hp
      · rw [← hzero] at hbj ⊢
        have hbz : b j = 0 := le_antisymm hbj.2 hbj.1
        simp [hbz,hg₀]
      · by_cases hbig : η ≤ |b j/p j-z j|
        · have hδ := hgap μ ν (C j) (A ∩ C j) inter_subset_right
            (hA.inter (hMeas j)) hp (hvol j) hbig
          have hm : (p j/v j)^(1-β) ≤ M^(1-β) :=
            Real.rpow_le_rpow (div_nonneg hp.le (hvol j).le)
              ((div_le_iff₀ (hvol j)).mpr hgood) (sub_nonneg.mpr hβ'.le)
          have hw : 0 ≤ cellWeight β μ ν (C j) :=
            mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg (hvol j).le _)
          have hmass : p j ≤ M^(1-β)*D j/c := by
            calc
              _ = (p j/v j)^(1-β)*cellWeight β μ ν (C j) :=
                (cellWeight_times_density μ ν _ hp (hvol j)).symm
              _ ≤ M^(1-β)*cellWeight β μ ν (C j) := mul_le_mul_of_nonneg_right hm hw
              _ ≤ _ := by
                rw [mul_div_assoc]
                exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).mpr (by
                  simpa only [mul_comm] using hδ)) (Real.rpow_nonneg hM.le _)
          have hprod : p j*z j ∈ Icc (0:ℝ) (p j) :=
            ⟨mul_nonneg hp.le hzj.1,mul_le_of_le_one_right hp.le hzj.2⟩
          have hab : |b j-p j*z j| ≤ p j := abs_le.mpr ⟨by linarith [hbj.1,hprod.2],
            by linarith [hbj.2,hprod.1]⟩
          linarith [hab.trans hmass,mul_nonneg hη.le hp.le]
        · have hfactor : |b j-p j*z j| = p j*|b j/p j-z j| := by
            symm
            calc
              _ = |p j| * |b j/p j-z j| := by rw [abs_of_nonneg hp.le]
              _ = |p j*(b j/p j-z j)| := (abs_mul _ _).symm
              _ = _ := by congr 1; field_simp [hp.ne']
          rw [hfactor]
          have h := mul_le_mul_of_nonneg_left (lt_of_not_ge hbig).le hp.le
          linarith
    · rw [if_neg hgood]
      have hprod : p j*z j ∈ Icc (0:ℝ) (p j) :=
        ⟨mul_nonneg hp₀ hzj.1,mul_le_of_le_one_right hp₀ hzj.2⟩
      have hab : |b j-p j*z j| ≤ p j := abs_le.mpr ⟨by linarith [hbj.1,hprod.2],
        by linarith [hbj.2,hprod.1]⟩
      linarith [mul_nonneg hη.le hp₀]
  rw [hparts A hA]
  change |(∑ j, b j)-(∑ j, p j*z j)| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |b j-p j*z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (η*p j+M^(1-β)*D j/c+(if p j ≤ M*v j then 0 else p j)) :=
      Finset.sum_le_sum fun j _ ↦ hdiff j
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hp1,mul_one, ← Finset.sum_div, ← Finset.mul_sum]
      rfl

theorem uniformization_mass_stability (μ₁ μ₂ ν : Measure X) [IsFiniteMeasure ν]
    (C : J → Set X) (A : Set X) (hν : ∀ j, 0 < ν.real (C j)) :
    |uniformizedMass μ₁ ν C A-uniformizedMass μ₂ ν C A| ≤
      ∑ j, |μ₁.real (C j)-μ₂.real (C j)| := by
  unfold uniformizedMass
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  let r := ν.real (A ∩ C j)/ν.real (C j)
  have hr : r ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg measureReal_nonneg (hν j).le,
      (div_le_one (hν j)).mpr (measureReal_mono inter_subset_right)⟩
  change |μ₁.real (C j)*r-μ₂.real (C j)*r| ≤ _
  rw [← sub_mul,abs_mul,abs_of_nonneg hr.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hr.2

#print axioms quantitative_partition_uniformization
#print axioms uniformization_mass_stability

end
end WassersteinHarmonicMapUniqueness
