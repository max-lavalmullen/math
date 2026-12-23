import MathProofs.BetaPublishedClassification

/-! The paper's unique-crossing corollary, for the actual beta CDFs. -/
namespace BetaTails
open Set MeasureTheory Filter
noncomputable section

theorem betaCDF_x_continuous {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (betaCDF a b) (Icc 0 1) := by
  unfold betaCDF
  have h : IntegrableOn (betaKernel a b) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one enorm_ne_top).1
      (betaKernel_integrable ha hb)
  simpa only [uIcc_of_le zero_le_one] using (intervalIntegral.continuousOn_primitive_interval h).div_const
    (∫ y in (0:ℝ)..1, betaKernel a b y)

theorem betaCDF_x_derivative {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (betaCDF a b)
      (betaKernel a b x / (∫ y in (0:ℝ)..1, betaKernel a b y)) x := by
  have hI : IntervalIntegrable (betaKernel a b) volume 0 x := by
    apply (betaKernel_integrable ha hb).mono_set
    rw [uIcc_of_le hx.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hx.2.le
  have hm : StronglyMeasurable (betaKernel a b) :=
    (by unfold betaKernel; fun_prop : Measurable (betaKernel a b)).stronglyMeasurable
  have hC : ContinuousAt (betaKernel a b) x := by
    unfold betaKernel
    exact (continuousAt_id.rpow_const (Or.inl hx.1.ne')).mul
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (sub_pos.mpr hx.2).ne'))
  exact (intervalIntegral.integral_hasDerivAt_right hI hm.stronglyMeasurableAtFilter hC).div_const _

theorem betaLogWeight_hasDerivAt {a b x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (betaLogWeight a b) ((a-(a+b)*x)/(x*(1-x))) x := by
  have h₁ := ((hasDerivAt_id x).log hx.1.ne').const_mul a
  have h₂ := ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).log
    (sub_pos.mpr hx.2).ne')).const_mul b
  apply (h₁.add h₂).congr_deriv
  simp only [id_eq]
  field_simp [hx.1.ne',(sub_pos.mpr hx.2).ne']
  ring

theorem betaLogWeight_two_sides {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (betaLogWeight a b) (Ioc 0 (mean a b)) ∧
    StrictAntiOn (betaLogWeight a b) (Ico (mean a b) 1) := by
  have hm₀ : 0 < mean a b := div_pos ha (add_pos ha hb)
  have hm₁ : mean a b < 1 := (div_lt_one (add_pos ha hb)).2 (by linarith)
  have hcont : ContinuousOn (betaLogWeight a b) (Ioo 0 1) :=
    continuousOn_of_forall_continuousAt (fun _ hx => (betaLogWeight_hasDerivAt hx).continuousAt)
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Ioc 0 (mean a b))
    · exact hcont.mono (fun _ hx => ⟨hx.1,hx.2.trans_lt hm₁⟩)
    · rw [interior_Ioc]
      intro x hx
      have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans hm₁⟩
      rw [(betaLogWeight_hasDerivAt hx').deriv]
      have H := (lt_div_iff₀ (add_pos ha hb)).1 hx.2
      exact div_pos (by linarith) (mul_pos hx'.1 (sub_pos.mpr hx'.2))
  · apply strictAntiOn_of_deriv_neg (convex_Ico (mean a b) 1)
    · exact hcont.mono (fun _ hx => ⟨hm₀.trans_le hx.1,hx.2⟩)
    · rw [interior_Ico]
      intro x hx
      have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hm₀.trans hx.1,hx.2⟩
      rw [(betaLogWeight_hasDerivAt hx').deriv]
      have H := (div_lt_iff₀ (add_pos ha hb)).1 hx.1
      exact div_neg_of_neg_of_pos (by linarith) (mul_pos hx'.1 (sub_pos.mpr hx'.2))

theorem beta_difference_derivative_root_weight {a b k₁ k₂ x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk₁ : 0 < k₁) (hkk : k₁ < k₂)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1)
    (hX : deriv (fun t => fixedMeanCDF a b t k₂ - fixedMeanCDF a b t k₁) x = 0)
    (hY : deriv (fun t => fixedMeanCDF a b t k₂ - fixedMeanCDF a b t k₁) y = 0) :
    betaLogWeight a b x = betaLogWeight a b y := by
  let Z (k : ℝ) := ∫ t in (0:ℝ)..1, betaKernel (k*a) (k*b) t
  have hk₂ := hk₁.trans hkk
  have hZ (k : ℝ) (hk : 0 < k) : 0 < Z k :=
    betaNormalizer_pos (mul_pos hk ha) (mul_pos hk hb)
  have hRoot (t : ℝ) (ht : t ∈ Ioo 0 1)
      (h : deriv (fun t => fixedMeanCDF a b t k₂ - fixedMeanCDF a b t k₁) t = 0) :
      Real.exp ((k₂-k₁)*betaLogWeight a b t) = Z k₂/Z k₁ := by
    have H := (betaCDF_x_derivative (mul_pos hk₂ ha) (mul_pos hk₂ hb) ht).sub
      (betaCDF_x_derivative (mul_pos hk₁ ha) (mul_pos hk₁ hb) ht)
    change HasDerivAt (fun t => fixedMeanCDF a b t k₂ - fixedMeanCDF a b t k₁)
      (betaKernel (k₂*a) (k₂*b) t/Z k₂-betaKernel (k₁*a) (k₁*b) t/Z k₁) t at H
    rw [H.deriv,sub_eq_zero,div_eq_div_iff (hZ k₂ hk₂).ne' (hZ k₁ hk₁).ne'] at h
    have he := betaKernel_tilt_factor (a := a) (b := b) (c := k₁) (t := k₂-k₁) ht
    rw [show k₁+(k₂-k₁) = k₂ by ring] at he
    rw [← he] at h
    have hp : 0 < betaKernel (k₁*a) (k₁*b) t :=
      mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)
    apply (eq_div_iff (hZ k₁ hk₁).ne').2
    apply mul_left_cancel₀ hp.ne'
    linear_combination h
  have H := Real.exp_injective ((hRoot x hx hX).trans (hRoot y hy hY).symm)
  exact mul_left_cancel₀ (sub_pos.mpr hkk).ne' H

theorem beta_difference_critical_at_most_two {a b k₁ k₂ x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk₁ : 0 < k₁) (hkk : k₁ < k₂)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hz : z < 1)
    (hX : deriv (fun t => fixedMeanCDF a b t k₂ - fixedMeanCDF a b t k₁) x = 0)
    (hY : deriv (fun t => fixedMeanCDF a b t k₂ - fixedMeanCDF a b t k₁) y = 0)
    (hZ : deriv (fun t => fixedMeanCDF a b t k₂ - fixedMeanCDF a b t k₁) z = 0) : False := by
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx,hxy.trans (hyz.trans hz)⟩
  have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hx.trans hxy,hyz.trans hz⟩
  have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨hy'.1.trans hyz,hz⟩
  have ⟨hM,hA⟩ := betaLogWeight_two_sides ha hb
  by_cases h : y ≤ mean a b
  · exact (hM ⟨hx,hxy.le.trans h⟩ ⟨hy'.1,h⟩ hxy).ne
      (beta_difference_derivative_root_weight ha hb hk₁ hkk hx' hy' hX hY)
  · exact (hA ⟨le_of_not_ge h,hy'.2⟩ ⟨(le_of_not_ge h).trans hyz.le,hz⟩ hyz).ne
      (beta_difference_derivative_root_weight ha hb hk₁ hkk hy' hz' hY hZ).symm

theorem published_beta_unique_crossing {a b k₁ k₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hm : mean a b ≠ 1/2) (hk₁ : 0 < k₁) (hkk : k₁ < k₂) :
    ∃ x ∈ Ioo (min (mean a b) (1/2)) (max (mean a b) (1/2)),
      fixedMeanCDF a b x k₂ = fixedMeanCDF a b x k₁ ∧
      ∀ y ∈ Ioo (0:ℝ) 1, fixedMeanCDF a b y k₂ = fixedMeanCDF a b y k₁ → y=x := by
  let F := fun t => fixedMeanCDF a b t k₂ - fixedMeanCDF a b t k₁
  let lo := min (mean a b) (1/2)
  let hi := max (mean a b) (1/2)
  have hm₀ : 0 < mean a b := div_pos ha (add_pos ha hb)
  have hm₁ : mean a b < 1 := (div_lt_one (add_pos ha hb)).2 (by linarith)
  have hLo : 0 < lo := lt_min hm₀ (by norm_num)
  have hHi : hi < 1 := max_lt hm₁ (by norm_num)
  have hLH : lo < hi := min_lt_max.mpr hm
  have hk₂ := hk₁.trans hkk
  have hFL : F lo < 0 := sub_neg.mpr
    (original_beta_left_exterior_all ha hb hLo le_rfl (fun h => hm h.1) hk₁ hk₂ hkk)
  have hFR : 0 < F hi := sub_pos.mpr
    (original_beta_right_exterior_all ha hb hHi le_rfl (fun h => hm h.1) hk₁ hk₂ hkk)
  have hC : ContinuousOn F (Icc 0 1) :=
    (betaCDF_x_continuous (mul_pos hk₂ ha) (mul_pos hk₂ hb)).sub
      (betaCDF_x_continuous (mul_pos hk₁ ha) (mul_pos hk₁ hb))
  obtain ⟨x,hx,hxZ⟩ := intermediate_strict_value hLH
    (hC.mono (fun _ hy => ⟨hLo.le.trans hy.1,hy.2.trans hHi.le⟩)) (Or.inl ⟨hFL,hFR⟩)
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hLo.trans hx.1,hx.2.trans hHi⟩
  have hZero : F 0 = 0 := by simp [F,fixedMeanCDF,betaCDF]
  have hOne : F 1 = 0 := by
    simp [F,fixedMeanCDF,betaCDF,(betaNormalizer_pos (mul_pos hk₂ ha) (mul_pos hk₂ hb)).ne',
      (betaNormalizer_pos (mul_pos hk₁ ha) (mul_pos hk₁ hb)).ne']
  have hU (s t : ℝ) (hs : 0 < s) (ht : t < 1) (hst : s<t)
      (hz₁ : F s = 0) (hz₂ : F t = 0) : False := by
    obtain ⟨u,hu,hU⟩ := exists_deriv_eq_zero hs
      (hC.mono fun _ hh => ⟨hh.1,hh.2.trans (hst.trans ht).le⟩) (hZero.trans hz₁.symm)
    obtain ⟨v,hv,hV⟩ := exists_deriv_eq_zero hst
      (hC.mono fun _ hh => ⟨hs.le.trans hh.1,hh.2.trans ht.le⟩) (hz₁.trans hz₂.symm)
    obtain ⟨w,hw,hW⟩ := exists_deriv_eq_zero ht
      (hC.mono fun _ hh => ⟨(hs.trans hst).le.trans hh.1,hh.2⟩) (hz₂.trans hOne.symm)
    exact beta_difference_critical_at_most_two ha hb hk₁ hkk hu.1
      (hu.2.trans hv.1) (hv.2.trans hw.1) hw.2 hU hV hW
  refine ⟨x,hx,sub_eq_zero.mp hxZ,?_⟩
  intro y hy hyZ
  have hY : F y = 0 := sub_eq_zero.mpr hyZ
  rcases lt_trichotomy y x with h | h | h
  · exact False.elim (hU y x hy.1 hx'.2 h hY hxZ)
  · exact h
  · exact False.elim (hU x y hx'.1 hy.2 h hxZ hY)

#print axioms published_beta_unique_crossing
end
end BetaTails
