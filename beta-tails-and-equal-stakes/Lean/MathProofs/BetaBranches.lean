import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Algebra and real comparison of the two matched levels in the beta proof. -/
namespace BetaTails
open Set

noncomputable section

def leftLevel (A u : ℝ) : ℝ :=
  -Real.log (1-u) - A * Real.log (1+u/A)

def rightLevel (A v : ℝ) : ℝ :=
  -Real.log (1+v) - A * Real.log (1-v/A)

theorem hasDerivAt_leftLevel {A u : ℝ} (hA : 0 < A) (hu₀ : 0 ≤ u) (hu₁ : u < 1) :
    HasDerivAt (leftLevel A) ((A+1)*u/((1-u)*(A+u))) u := by
  have hp := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log
    (show 1-u ≠ 0 by linarith)
  have hq := ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).div_const A)).log
    (show 1+u/A ≠ 0 from ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hu₀ hA.le)))
  convert hp.neg.sub (hq.const_mul A) using 1
  simp only [zero_sub,zero_add,id_eq]
  field_simp [show 1-u ≠ 0 by linarith, show A+u ≠ 0 by positivity, hA.ne']
  <;> ring

theorem hasDerivAt_rightLevel {A v : ℝ} (hA : 0 < A) (hv₀ : 0 ≤ v) (hvA : v < A) :
    HasDerivAt (rightLevel A) ((A+1)*v/((1+v)*(A-v))) v := by
  have hp := ((hasDerivAt_const v (1 : ℝ)).add (hasDerivAt_id v)).log
    (show 1+v ≠ 0 by positivity)
  have hq := ((hasDerivAt_const v (1 : ℝ)).sub ((hasDerivAt_id v).div_const A)).log
    (show 1-v/A ≠ 0 by
      exact ne_of_gt (sub_pos.mpr ((div_lt_iff₀ hA).2 (by simpa using hvA))))
  convert hp.neg.sub (hq.const_mul A) using 1
  simp only [zero_sub,zero_add,id_eq]
  field_simp [show 1+v ≠ 0 by positivity, show A-v ≠ 0 by linarith, hA.ne']
  <;> ring

theorem leftLevel_strictMono {A : ℝ} (hA : 0 < A) :
    StrictMonoOn (leftLevel A) (Ico 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · intro u hu
    exact (hasDerivAt_leftLevel hA hu.1 hu.2).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ico] at hu
    rw [(hasDerivAt_leftLevel hA hu.1.le hu.2).deriv]
    exact div_pos (mul_pos (by positivity) hu.1)
      (mul_pos (sub_pos.mpr hu.2) (add_pos_of_pos_of_nonneg hA hu.1.le))

theorem rightLevel_strictMono {A : ℝ} (hA : 0 < A) :
    StrictMonoOn (rightLevel A) (Ico 0 A) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · intro v hv
    exact (hasDerivAt_rightLevel hA hv.1 hv.2).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ico] at hv
    rw [(hasDerivAt_rightLevel hA hv.1.le hv.2).deriv]
    exact div_pos (mul_pos (by positivity) hv.1)
      (mul_pos (add_pos_of_pos_of_nonneg zero_lt_one hv.1.le) (sub_pos.mpr hv.2))

def levelDifference (A r u : ℝ) : ℝ := rightLevel A (r*u) - leftLevel A u

theorem hasDerivAt_levelDifference {A r u : ℝ} (hA : 0 < A) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hu₁ : u < 1) (hru : r*u < A) :
    HasDerivAt (levelDifference A r)
      ((((A+1)*u*(r+1)) * (A*(r-1)-(A-1)*r*u)) /
        (((1+r*u)*(A-r*u))*((1-u)*(A+u)))) u := by
  have hR := hasDerivAt_rightLevel hA (mul_nonneg hr hu) hru
  have hU := (hasDerivAt_id u).const_mul r
  have hD := (hR.comp u hU).sub (hasDerivAt_leftLevel hA hu hu₁)
  convert hD using 1
  simp only [id_eq, mul_one]
  field_simp [show 1+r*u ≠ 0 from ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hr hu)),
    show A-r*u ≠ 0 by linarith, show 1-u ≠ 0 by linarith,
    show A+u ≠ 0 from ne_of_gt (add_pos_of_pos_of_nonneg hA hu)]
  <;> ring

theorem levelDifference_zero (A r : ℝ) : levelDifference A r 0 = 0 := by
  simp [levelDifference,leftLevel,rightLevel]

theorem levelDifference_deriv_sign {A r u : ℝ} (hA : 0 < A) (hr : 0 ≤ r)
    (hu : 0 < u) (hu₁ : u < 1) (hru : r*u < A) :
    (0 < deriv (levelDifference A r) u ↔ 0 < A*(r-1)-(A-1)*r*u) ∧
    (deriv (levelDifference A r) u < 0 ↔ A*(r-1)-(A-1)*r*u < 0) := by
  rw [(hasDerivAt_levelDifference hA hr hu.le hu₁ hru).deriv]
  have hN : 0 < (A+1)*u*(r+1) :=
    mul_pos (mul_pos (by linarith) hu) (by linarith)
  have hD : 0 < ((1+r*u)*(A-r*u))*((1-u)*(A+u)) :=
    mul_pos (mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hr hu.le)) (sub_pos.mpr hru))
      (mul_pos (sub_pos.mpr hu₁) (by linarith))
  rw [lt_div_iff₀ hD,div_lt_iff₀ hD,zero_mul]
  refine ⟨mul_pos_iff_of_pos_left hN, ?_⟩
  exact ⟨fun h => lt_of_not_ge fun hn => (not_lt_of_ge (mul_nonneg hN.le hn)) h,
    mul_neg_of_pos_of_neg hN⟩

#print axioms hasDerivAt_leftLevel
#print axioms hasDerivAt_rightLevel
#print axioms leftLevel_strictMono
#print axioms rightLevel_strictMono
#print axioms levelDifference_deriv_sign
end
end BetaTails
