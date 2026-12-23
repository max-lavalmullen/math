import MathProofs.BetaMeanJacobian

/-! Linear change of coordinates from the two sides of the mean. -/
namespace BetaTails
open Set MeasureTheory

noncomputable section

theorem referenceMean_mul_width {A : ℝ} (hA : 0 < A) :
    referenceMean A*(1+A) = 1 := by
  unfold referenceMean
  rw [one_div_mul_eq_div,show (1+A)/(A+1) = (A+1)/(A+1) by rw [add_comm 1 A]]
  exact div_self (by positivity)

theorem mean_left_affine_image {A : ℝ} (hA : 0 < A) :
    (fun u : ℝ => referenceMean A*(1-u)) '' Ioo 0 1 = Ioo 0 (referenceMean A) := by
  let m := referenceMean A
  have hm := (referenceMean_mem hA).1
  change (fun u : ℝ => m*(1-u)) '' Ioo 0 1 = Ioo 0 m
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨mul_pos hm (sub_pos.mpr hu.2), mul_lt_of_lt_one_right hm (by linarith [hu.1])⟩
  · intro hx
    refine ⟨1-x/m,⟨?_,?_⟩,?_⟩
    · exact sub_pos.mpr ((div_lt_iff₀ hm).2 (by simpa using hx.2))
    · exact sub_lt_self _ (div_pos hx.1 hm)
    · change m * (1-(1-x/m)) = x
      rw [sub_sub_cancel,mul_comm,div_mul_cancel₀ _ hm.ne']

theorem mean_right_affine_image {A : ℝ} (hA : 0 < A) :
    (fun v : ℝ => referenceMean A*(1+v)) '' Ioo 0 A = Ioo (referenceMean A) 1 := by
  let m := referenceMean A
  have hm := (referenceMean_mem hA).1
  have hM := referenceMean_mul_width hA
  change (fun v : ℝ => m*(1+v)) '' Ioo 0 A = Ioo m 1
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨?_, (right_affine_coordinate_mem hA hv).2⟩
    have h := mul_lt_mul_of_pos_left (lt_add_of_pos_right 1 hv.1) hm
    simpa using h
  · intro hx
    refine ⟨x/m-1,⟨?_,?_⟩,?_⟩
    · exact sub_pos.mpr ((lt_div_iff₀ hm).2 (by simpa using hx.1))
    · have h := (div_lt_iff₀ hm).2 (show x < (1+A)*m by simpa only [mul_comm (1+A) m, show m*(1+A)=1 from hM] using hx.2)
      linarith only [h]
    · change m * (1+(x/m-1)) = x
      rw [show 1+(x/m-1)=x/m by ring,mul_comm,div_mul_cancel₀ _ hm.ne']

theorem left_affine_deriv (A u : ℝ) :
    HasDerivAt (fun w : ℝ => referenceMean A*(1-w)) (-referenceMean A) u := by
  convert (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul (referenceMean A)) using 1
  ring

theorem right_affine_deriv (A v : ℝ) :
    HasDerivAt (fun w : ℝ => referenceMean A*(1+w)) (referenceMean A) v := by
  simpa using (((hasDerivAt_const v (1 : ℝ)).add (hasDerivAt_id v)).const_mul (referenceMean A))

theorem mean_left_affine_integral {A : ℝ} (hA : 0 < A) (f : ℝ → ℝ) :
    (∫ x in Ioo (0 : ℝ) (referenceMean A), f x) =
      ∫ u in Ioo (0 : ℝ) 1, referenceMean A * f (referenceMean A*(1-u)) := by
  rw [← mean_left_affine_image hA]
  have hm := (referenceMean_mem hA).1
  have hi : InjOn (fun u : ℝ => referenceMean A*(1-u)) (Ioo 0 1) := by
    intro u _ v _ h
    exact sub_right_injective (mul_left_cancel₀ hm.ne' h)
  simpa only [abs_neg,abs_of_pos hm,smul_eq_mul] using
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u _ => (left_affine_deriv A u).hasDerivWithinAt) hi f

theorem mean_right_affine_integral {A : ℝ} (hA : 0 < A) (f : ℝ → ℝ) :
    (∫ x in Ioo (referenceMean A) (1 : ℝ), f x) =
      ∫ v in Ioo (0 : ℝ) A, referenceMean A * f (referenceMean A*(1+v)) := by
  rw [← mean_right_affine_image hA]
  have hm := (referenceMean_mem hA).1
  have hi : InjOn (fun v : ℝ => referenceMean A*(1+v)) (Ioo 0 A) := by
    intro u _ v _ h
    exact add_left_cancel (mul_left_cancel₀ hm.ne' h)
  simpa only [abs_of_pos hm,smul_eq_mul] using
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun v _ => (right_affine_deriv A v).hasDerivWithinAt) hi f

theorem mean_left_affine_integrable {A : ℝ} (hA : 0 < A) (f : ℝ → ℝ) :
    IntegrableOn f (Ioo (0 : ℝ) (referenceMean A)) ↔
      IntegrableOn (fun u => referenceMean A * f (referenceMean A*(1-u))) (Ioo 0 1) := by
  rw [← mean_left_affine_image hA]
  have hm := (referenceMean_mem hA).1
  have hi : InjOn (fun u : ℝ => referenceMean A*(1-u)) (Ioo 0 1) := by
    intro u _ v _ h
    exact sub_right_injective (mul_left_cancel₀ hm.ne' h)
  simpa only [abs_neg,abs_of_pos hm,smul_eq_mul] using
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun u _ => (left_affine_deriv A u).hasDerivWithinAt) hi f

theorem mean_right_affine_integrable {A : ℝ} (hA : 0 < A) (f : ℝ → ℝ) :
    IntegrableOn f (Ioo (referenceMean A) (1 : ℝ)) ↔
      IntegrableOn (fun v => referenceMean A * f (referenceMean A*(1+v))) (Ioo 0 A) := by
  rw [← mean_right_affine_image hA]
  have hm := (referenceMean_mem hA).1
  have hi : InjOn (fun v : ℝ => referenceMean A*(1+v)) (Ioo 0 A) := by
    intro u _ v _ h
    exact add_left_cancel (mul_left_cancel₀ hm.ne' h)
  simpa only [abs_of_pos hm,smul_eq_mul] using
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun v _ => (right_affine_deriv A v).hasDerivWithinAt) hi f

#print axioms mean_left_affine_integral
#print axioms mean_right_affine_integral
end
end BetaTails
