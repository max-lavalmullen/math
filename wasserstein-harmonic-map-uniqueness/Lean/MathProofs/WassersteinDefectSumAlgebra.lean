import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Integrate a finite collection of the pointwise heat-defect
inequalities without losing the sign of the entropy term. -/
open MeasureTheory Filter Set
open scoped BigOperators
namespace WassersteinHarmonicMapUniqueness

theorem integral_defect_le_entropy_sum {X I J : Type*} [MeasurableSpace X]
    [Fintype I] [Fintype J] {μ : Measure X}
    (k o n : I → J → X → ℝ) (m : I → X → ℝ)
    (ik : ∀ i j, Integrable (k i j) μ) (io : ∀ i j, Integrable (o i j) μ)
    (inew : ∀ i j, Integrable (n i j) μ) (im : ∀ i, Integrable (m i) μ)
    (h : ∀ᵐ x ∂μ, ∀ i, (1/2:ℝ)*(∑ j,k i j x) ≤
        (1/2:ℝ)*(∑ j,(o i j x-n i j x))-m i x)
    (comp : (∑ i,∑ j,∫ x,o i j x ∂μ) ≤ (∑ i,∑ j,∫ x,n i j x ∂μ)) :
    (1/2:ℝ)*(∫ x,∑ i,∑ j,k i j x ∂μ) ≤ -(∑ i,∫ x,m i x ∂μ) := by
  let a (x : X) := ∑ i,∑ j,k i j x
  let b (i : I) (x : X) := ∑ j,(o i j x-n i j x)
  let y (i : I) (x : X) := (1/2:ℝ)*b i x-m i x
  have Ia : Integrable a μ := integrable_finset_sum Finset.univ (fun i _ ↦
    integrable_finset_sum Finset.univ (fun j _ ↦ ik i j))
  have Ib (i : I) : Integrable (b i) μ := integrable_finset_sum Finset.univ fun j _ ↦ (io i j).sub (inew i j)
  have Iy (i : I) : Integrable (y i) μ := ((Ib i).const_mul _).sub (im i)
  have H : ∀ᵐ x ∂μ, (1/2:ℝ)*a x ≤ ∑ i,y i x := by
    filter_upwards [h] with x hx
    change (1/2:ℝ)*(∑ i,∑ j,k i j x) ≤ _
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hx i
  have P := integral_mono_ae (Ia.const_mul (1/2:ℝ))
    (integrable_finset_sum Finset.univ fun i _ ↦ Iy i) H
  have Pb (i : I) : (∫ x,b i x ∂μ) = (∑ j,∫ x,o i j x ∂μ)-(∑ j,∫ x,n i j x ∂μ) := by
    change (∫ x,∑ j,(o i j x-n i j x) ∂μ) = _
    rw [integral_finset_sum (μ:=μ) Finset.univ
      (f:=fun j x ↦ o i j x-n i j x) (fun j _ ↦ (io i j).sub (inew i j))]
    have E (j : J) : (∫ x,o i j x-n i j x ∂μ) =
        (∫ x,o i j x ∂μ)-(∫ x,n i j x ∂μ) := integral_sub (io i j) (inew i j)
    simp_rw [E,Finset.sum_sub_distrib]
  have Py (i : I) : (∫ x,y i x ∂μ) = (1/2:ℝ)*((∑ j,∫ x,o i j x ∂μ)-
      (∑ j,∫ x,n i j x ∂μ))-(∫ x,m i x ∂μ) := by
    calc
      _ = (∫ x,(1/2:ℝ)*b i x ∂μ)-(∫ x,m i x ∂μ) := integral_sub ((Ib i).const_mul _) (im i)
      _ = _ := by rw [integral_const_mul,Pb]
  change (∫ x,(1/2:ℝ)*a x ∂μ) ≤ ∫ x,∑ i,y i x ∂μ at P
  rw [integral_const_mul,integral_finset_sum _ (fun i _ ↦ Iy i)] at P
  have E : (∑ i, ∫ x,y i x ∂μ) =
      (1/2:ℝ)*((∑ i,∑ j,∫ x,o i j x ∂μ)-(∑ i,∑ j,∫ x,n i j x ∂μ))-
        (∑ i,∫ x,m i x ∂μ) := by
    simp_rw [Py]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
  rw [E] at P
  have T : (1/2:ℝ)*((∑ i,∑ j,∫ x,o i j x ∂μ)-(∑ i,∑ j,∫ x,n i j x ∂μ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr comp)
  exact P.trans (by linarith)

#print axioms integral_defect_le_entropy_sum
end WassersteinHarmonicMapUniqueness
