import MathProofs.SequentialFairWeightedCLT
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Actual finite log-likelihood coefficients in the local parameterization,
with their behavior at zero taking the removable values. -/
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section

def logStep : ℝ → ℝ :=
  Function.update (fun x ↦ Real.log (1-x)/x) 0 (-1)

def atanhStep : ℝ → ℝ :=
  Function.update (fun x ↦ ((Real.log (1+x)-Real.log (1-x))/2)/x) 0 1

theorem logStep_continuousAt_zero : ContinuousAt logStep 0 := by
  have H := (show HasDerivAt Real.log 1 ((1:ℝ) - id 0) from by
    simpa using (Real.hasDerivAt_log (show (1:ℝ) ≠ 0 by norm_num))).comp 0
    ((hasDerivAt_id (0:ℝ)).const_sub (1:ℝ))
  have H' : HasDerivAt (fun x : ℝ ↦ Real.log (1-x)) (-1) 0 := by simpa [Function.comp_def] using H
  simpa [logStep] using H'.continuousAt_div

theorem atanhStep_continuousAt_zero : ContinuousAt atanhStep 0 := by
  have H := (show HasDerivAt Real.log 1 ((1:ℝ) + id 0) from by
    simpa using (Real.hasDerivAt_log (show (1:ℝ) ≠ 0 by norm_num))).comp 0
    ((hasDerivAt_id (0:ℝ)).const_add (1:ℝ))
  have H' : HasDerivAt (fun x : ℝ ↦ Real.log (1+x)) 1 0 := by simpa [Function.comp_def] using H
  have J := (show HasDerivAt Real.log 1 ((1:ℝ) - id 0) from by
    simpa using (Real.hasDerivAt_log (show (1:ℝ) ≠ 0 by norm_num))).comp 0
    ((hasDerivAt_id (0:ℝ)).const_sub (1:ℝ))
  have J' : HasDerivAt (fun x : ℝ ↦ Real.log (1-x)) (-1) 0 := by simpa [Function.comp_def] using J
  have K : HasDerivAt (fun x : ℝ ↦ (Real.log (1+x)-Real.log (1-x))/2) 1 0 := by
    convert (H'.sub J').div_const (2:ℝ) using 1 <;> norm_num
  simpa [atanhStep] using K.continuousAt_div

theorem logStep_defactored (x : ℝ) : Real.log (1-x) = x * logStep x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [logStep,Function.update_of_ne hx]
    field_simp <;> ring

theorem atanhStep_defactored (x : ℝ) :
    (Real.log (1+x)-Real.log (1-x))/2 = x * atanhStep x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [atanhStep,Function.update_of_ne hx]
    field_simp <;> ring

def localAccuracy (T : ℕ) (a : ℝ) : ℝ := a / Real.sqrt (T:ℝ)

def localLogBaseline (T t : ℕ) (a : ℝ) : ℝ :=
  (t:ℝ)/2 * Real.log (1-(localAccuracy T a)^2)

def localLogTilt (T t : ℕ) (a : ℝ) : ℝ :=
  Real.sqrt (t:ℝ) * ((Real.log (1+localAccuracy T a) - Real.log (1-localAccuracy T a))/2)

theorem localAccuracy_tendsto_zero {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun T ↦ localAccuracy T (a T)) atTop (𝓝 0) := by
  have hs : Tendsto (fun T : ℕ ↦ Real.sqrt (T:ℝ)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  have H := ha.mul (tendsto_inv_atTop_zero.comp hs)
  simpa [localAccuracy,div_eq_mul_inv] using H

theorem localLogBaseline_eq {T : ℕ} (hT : T ≠ 0) (t : ℕ) (a : ℝ) :
    localLogBaseline T t a =
      ((t:ℝ)/(T:ℝ)) * a^2/2 * logStep ((localAccuracy T a)^2) := by
  have ht : (T:ℝ) ≠ 0 := by exact_mod_cast hT
  unfold localLogBaseline
  rw [logStep_defactored ((localAccuracy T a)^2)]
  have hX : (localAccuracy T a)^2 = a^2 / (T:ℝ) := by
    rw [localAccuracy,div_pow,Real.sq_sqrt (by positivity)]
  rw [hX]
  ring

theorem localLogTilt_eq {T : ℕ} (hT : T ≠ 0) (t : ℕ) (a : ℝ) :
    localLogTilt T t a =
      a * Real.sqrt ((t:ℝ)/(T:ℝ)) * atanhStep (localAccuracy T a) := by
  unfold localLogTilt
  rw [atanhStep_defactored,Real.sqrt_div (by positivity),localAccuracy]
  ring

theorem localLogBaseline_tendsto {a : ℕ → ℝ} {a₀ : ℝ} {t : ℕ → ℕ} {s : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hs : Tendsto (fun T ↦ (t T : ℝ)/(T:ℝ)) atTop (𝓝 s)) :
    Tendsto (fun T ↦ localLogBaseline T (t T) (a T)) atTop (𝓝 (-(a₀^2*s)/2)) := by
  have hX : Tendsto (fun T ↦ (localAccuracy T (a T))^2) atTop (𝓝 0) := by
    simpa using (localAccuracy_tendsto_zero ha).pow 2
  have hL := logStep_continuousAt_zero.tendsto.comp hX
  have h0 : logStep 0 = -1 := by simp [logStep]
  rw [h0] at hL
  have H := ((hs.mul (ha.pow 2)).div_const 2).mul hL
  convert H.congr' (Eventually.mono (eventually_gt_atTop (0:ℕ))
    (fun T hT ↦ (localLogBaseline_eq (Nat.ne_of_gt hT) (t T) (a T)).symm)) using 1
  congr 1
  ring

theorem localLogTilt_tendsto {a : ℕ → ℝ} {a₀ : ℝ} {t : ℕ → ℕ} {s : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hs : Tendsto (fun T ↦ (t T : ℝ)/(T:ℝ)) atTop (𝓝 s)) :
    Tendsto (fun T ↦ localLogTilt T (t T) (a T)) atTop (𝓝 (a₀*Real.sqrt s)) := by
  have hL := atanhStep_continuousAt_zero.tendsto.comp (localAccuracy_tendsto_zero ha)
  have h0 : atanhStep 0 = 1 := by simp [atanhStep]
  rw [h0] at hL
  have hS := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  have H := (ha.mul hS).mul hL
  have J := H.congr' (Eventually.mono (eventually_gt_atTop (0:ℕ))
    (fun T hT ↦ (localLogTilt_eq (Nat.ne_of_gt hT) (t T) (a T)).symm))
  simpa only [mul_one] using J

theorem relativeCount_local_affine {T t k : ℕ} {a : ℝ} (ht : 0 < t) (hk : k ≤ t)
    (ha : |localAccuracy T a| < 1) (state : Bool) :
    relativeCount (localAccuracy T a) t k state =
      Real.exp (localLogBaseline T t a +
        (if state then 1 else -1) * localLogTilt T t a * normalizedCount t k) := by
  have hR : (0:ℝ) < t := by exact_mod_cast ht
  have hS := (Real.sqrt_pos.2 hR).ne'
  rw [relativeCount_eq_exp ha _ _ hk]
  congr 1
  unfold localLogBaseline localLogTilt normalizedCount
  cases state <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp [hS] <;> ring

#print axioms localAccuracy_tendsto_zero
#print axioms localLogBaseline_tendsto
#print axioms localLogTilt_tendsto
#print axioms relativeCount_local_affine
end
end MathProofs.SequentialRobustLearning
