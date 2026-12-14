import MathProofs.WassersteinRMSEnergy

/-! The two singular laws are exact isometric lifts of the nonnegative
coordinate map. They agree when one coordinate vanishes and are distinct
when both coordinates are positive. -/
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def antipodalLaw {q : ℕ} (a : Coord q) : Measure (Coord q) :=
  (1/2 : ℝ≥0∞) • (Measure.dirac a + Measure.dirac (-a))

theorem antipodalLaw_neg {q : ℕ} (a : Coord q) : antipodalLaw (-a) = antipodalLaw a := by
  unfold antipodalLaw
  rw [neg_neg,add_comm]

instance antipodalLaw_probability {q : ℕ} (a : Coord q) : IsProbabilityMeasure (antipodalLaw a) := by
  constructor
  simp only [antipodalLaw,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul]
  rw [← two_mul,mul_one,div_eq_mul_inv,one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

theorem antipodalLaw_integral {q : ℕ} (a : Coord q) {f : Coord q → ℝ} (hf : Measurable f) :
    (∫ x,f x ∂antipodalLaw a) = (f a+f (-a))/2 := by
  rw [antipodalLaw,integral_smul_measure,integral_add_measure
    (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp [integral_dirac, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem antipodalLaw_coord_memLp {q : ℕ} (a : Coord q) (j : Fin q) :
    MemLp (fun x : Coord q ↦ x j) 2 (antipodalLaw a) := by
  have I (y : Coord q) : Integrable (fun x : Coord q ↦ (x j)^2) (Measure.dirac y) :=
    integrable_dirac (by simp)
  exact (memLp_two_iff_integrable_sq
    (measurable_pi_apply j).aestronglyMeasurable).mpr
      (((I a).add_measure (I (-a))).smul_measure (by simp))

theorem coordinateRMS_antipodalLaw {q : ℕ} (a : Coord q) (j : Fin q) :
    coordinateRMS (antipodalLaw a) j = |a j| := by
  rw [coordinateRMS, antipodalLaw_integral a ((measurable_pi_apply j).pow_const 2)]
  change Real.sqrt (((a j)^2+(-a j)^2)/2) = _
  rw [show ((a j)^2+(-a j)^2)/2 = (a j)^2 by ring,Real.sqrt_sq_eq_abs]

theorem antipodalLaw_wasserstein_upper {q : ℕ} (a b : Coord q) :
    wassersteinSquared (antipodalLaw a) (antipodalLaw b) ≤
      ENNReal.ofReal (∑ j : Fin q,(a j-b j)^2) := by
  let π : Measure (Coord q × Coord q) :=
    (1/2 : ℝ≥0∞) • (Measure.dirac (a,b) + Measure.dirac (-a,-b))
  have F : π.map Prod.fst = antipodalLaw a := by
    simp [π,antipodalLaw,Measure.map_smul,Measure.map_add,Measure.map_dirac,measurable_fst]
  have G : π.map Prod.snd = antipodalLaw b := by
    simp [π,antipodalLaw,Measure.map_smul,Measure.map_add,Measure.map_dirac,measurable_snd]
  unfold wassersteinSquared
  refine (iInf_le _ ⟨π,F,G⟩).trans_eq ?_
  let c (z : Coord q × Coord q) := ENNReal.ofReal (∑ j : Fin q,(z.1 j-z.2 j)^2)
  change (∫⁻ z,c z ∂π) = c (a,b)
  have M : Measurable c := (Finset.measurable_sum _ fun j _ ↦
    (((measurable_pi_apply j).comp measurable_fst).sub
      ((measurable_pi_apply j).comp measurable_snd)).pow_const 2).ennreal_ofReal
  have N : c (-a,-b) = c (a,b) := by
    unfold c
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by change (-a j - -b j)^2 = (a j-b j)^2; ring
  dsimp only [π]
  rw [lintegral_smul_measure,lintegral_add_measure,lintegral_dirac _ c,lintegral_dirac _ c,N]
  rw [smul_eq_mul, ← two_mul, ← mul_assoc]
  have E : (1/2 : ℝ≥0∞)*2 = 1 := by
    rw [div_eq_mul_inv,one_mul,ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  rw [E,one_mul]

theorem antipodalLaw_wasserstein_isometry_of_abs {q : ℕ} (a b : Coord q)
    (h : ∀ j : Fin q, (|a j|-|b j|)^2 = (a j-b j)^2) :
    wassersteinSquared (antipodalLaw a) (antipodalLaw b) =
      ENNReal.ofReal (∑ j : Fin q,(a j-b j)^2) := by
  apply le_antisymm (antipodalLaw_wasserstein_upper a b)
  have L := coordinateRMS_wassersteinSquared _ _ (antipodalLaw_coord_memLp a) (antipodalLaw_coord_memLp b)
  simpa only [coordinateRMS_antipodalLaw,h] using L

def signedAtom (u v : ℝ) : Coord 2 := ![u,v]

theorem antipodalSigns_same_on_axes (u v : ℝ) (h : u = 0 ∨ v = 0) :
    antipodalLaw (signedAtom u v) = antipodalLaw (signedAtom u (-v)) := by
  rcases h with rfl | rfl
  · have E : signedAtom 0 (-v) = -signedAtom 0 v := by
      ext j; fin_cases j <;> simp [signedAtom]
    rw [E,antipodalLaw_neg]
  · rw [neg_zero]

theorem antipodalSigns_distinct_interior {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    antipodalLaw (signedAtom u v) ≠ antipodalLaw (signedAtom u (-v)) := by
  intro H
  let a := signedAtom u v
  let b := signedAtom u (-v)
  have ab : b ≠ a := by
    intro E
    have C := congrFun E (1:Fin 2)
    change -v = v at C
    linarith
  have an : -b ≠ a := by
    intro E
    have C := congrFun E (0:Fin 2)
    change -u = u at C
    linarith
  have h := congrArg (fun μ : Measure (Coord 2) ↦ μ {a}) H
  change antipodalLaw a {a} = antipodalLaw b {a} at h
  have l : (1/2 : ℝ≥0∞) ≤ antipodalLaw a {a} := by
    rw [antipodalLaw,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply_of_mem (mem_singleton a)]
    exact le_mul_of_one_le_right' (le_add_right (le_refl 1))
  have r : antipodalLaw b {a} = 0 := by
    simp [antipodalLaw,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply,ab,an]
  rw [h,r] at l
  norm_num at l

#print axioms antipodalLaw_wasserstein_isometry_of_abs
#print axioms antipodalSigns_same_on_axes
#print axioms antipodalSigns_distinct_interior
end
end WassersteinHarmonicMapUniqueness
