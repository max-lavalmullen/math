import MathProofs.WassersteinDensityWeakDerivative
import MathProofs.WassersteinFluxWeakTesting

/-! The strong time-space continuity equation implies the compact test
derivative needed for the Euler transport comparison. -/
open MeasureTheory Set Filter Function
open scoped ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ}
local notation "Y" => (Fin q → ℝ)
local notation "P" => (ℝ × Y)

theorem regularized_drift_weak_test_derivative {r : P → ℝ} {j : P → Y} {b : P → Y}
    (rs : ContDiff ℝ 1 r) (js : ContDiff ℝ 1 j) (t : ℝ)
    (hb : ∀ x, r x • b x = j x)
    (eqn : ∀ z : Y, HasDerivAt (fun u ↦ r (u,z))
      (-(∑ i : Fin q, deriv (fun h : ℝ ↦ j (t,z+h • (Pi.single i 1 : Y)) i) 0)) t)
    {f : Y → ℝ} (fs : ContDiff ℝ 1 f) (fc : HasCompactSupport f) :
    HasDerivAt (fun u ↦ ∫ z, f z * r (u,z) ∂volume)
      (∫ z, r (t,z) * fderiv ℝ f z (b (t,z)) ∂volume) t := by
  have hw := regularized_density_compact_test_hasDerivAt rs fs.continuous fc t
  have sj : ContDiff ℝ 1 (fun z : Y ↦ j (t,z)) := js.comp (contDiff_const.prodMk contDiff_id)
  have hj (z : Y) (i : Fin q) :
      deriv (fun h : ℝ ↦ j (t,z+h • (Pi.single i 1 : Y)) i) 0 =
      fderiv ℝ (fun x : Y ↦ j (t,x) i) z (Pi.single i 1 : Y) := by
    let e : Y := Pi.single i 1
    let Ji (x : Y) := j (t,x) i
    have hJi : ContDiff ℝ 1 Ji := (contDiff_apply ℝ ℝ i).comp sj
    have hLine : HasDerivAt (fun h : ℝ ↦ z+h • e) e 0 :=
      (hasDerivAt_const (0:ℝ) z).add ((hasDerivAt_id (0:ℝ)).smul_const e) |>.congr_deriv (by simp)
    have hp := (hJi.differentiable_one (x:=z)).hasFDerivAt
    have hp' : HasFDerivAt Ji (fderiv ℝ Ji z) (z+(0:ℝ) • e) := by simpa only [zero_smul,add_zero] using hp
    exact (hp'.comp_hasDerivAt (0:ℝ) hLine).deriv
  have hd (z : Y) : fderiv ℝ r (t,z) (1,0) =
      -(∑ i : Fin q, fderiv ℝ (fun x : Y ↦ j (t,x) i) z (Pi.single i 1 : Y)) := by
    have hp : HasDerivAt (fun u : ℝ ↦ (u,z)) (1,0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    have A := (rs.differentiable_one (x:=(t,z))).hasFDerivAt.comp_hasDerivAt t hp
    simpa only [hj] using A.unique (eqn z)
  have H0 : (∫ z, f z * fderiv ℝ r (t,z) (1,0) ∂volume) =
      ∫ z, fderiv ℝ f z (j (t,z)) ∂volume := by
    simp_rw [hd,mul_neg,integral_neg,regularized_flux_compact_test_by_parts fs fc sj,neg_neg]
  rw [H0] at hw
  have he : (∫ z, fderiv ℝ f z (j (t,z)) ∂volume) =
      ∫ z, r (t,z) * fderiv ℝ f z (b (t,z)) ∂volume := by
    apply integral_congr_ae
    refine ae_of_all _ fun z ↦ ?_
    change fderiv ℝ f z (j (t,z)) = r (t,z) * fderiv ℝ f z (b (t,z))
    rw [← hb (t,z),map_smul,smul_eq_mul]
  rwa [he] at hw

#print axioms regularized_drift_weak_test_derivative
end
end WassersteinHarmonicMapUniqueness
