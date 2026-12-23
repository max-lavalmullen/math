import MathProofs.BetaCentralCritical
import MathProofs.BetaSmallConcentration
import MathProofs.BetaMidpointExterior

/-! The original continuous-parameter classification of the fixed-mean beta CDF. -/
namespace BetaTails
open Set Filter
open scoped Topology
noncomputable section

theorem positive_axis_max_of_end_limits {f : ℝ → ℝ} {L R : ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) (hR : Tendsto f atTop (𝓝 R))
    {t : ℝ} (ht : 0 < t) (hLt : L < f t) (hRt : R < f t) :
    ∃ k ∈ Ioi (0:ℝ), IsMaxOn f (Ioi 0) k := by
  obtain ⟨u,hu,hu'⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp
    (hL.eventually (Iio_mem_nhds hLt))
  obtain ⟨v,hv⟩ := eventually_atTop.1 (hR.eventually (Iio_mem_nhds hRt))
  let p := min u t / 2
  let q := max v t + 1
  have hp : 0 < p := half_pos (lt_min hu ht)
  have hpt : p < t := by dsimp [p]; linarith [min_le_right u t]
  have hpu : p < u := by dsimp [p]; linarith [min_le_left u t]
  have hqt : t < q := by dsimp [q]; linarith [le_max_right v t]
  have hqv : v ≤ q := by dsimp [q]; linarith [le_max_left v t]
  have htK : t ∈ Icc p q := ⟨hpt.le,hqt.le⟩
  obtain ⟨k,hK,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,htK⟩
    (hc.mono fun _ hy => hp.trans_le hy.1)
  refine ⟨k,hp.trans_le hK.1,?_⟩
  intro y hy
  by_cases h : y ∈ Icc p q
  · exact hmax h
  · have h' : y < p ∨ q < y := by
      by_contra! hh
      exact h hh
    obtain hp' | hq' := h'
    · exact (hu' (show y ∈ Ioo 0 u from ⟨hy,hp'.trans hpu⟩)).le.trans (hmax htK)
    · exact (hv y (hqv.trans hq'.le)).le.trans (hmax htK)

theorem intermediate_strict_value {f : ℝ → ℝ} {x y ℓ : ℝ}
    (hxy : x < y) (hc : ContinuousOn f (Icc x y))
    (h₁ : f x < ℓ ∧ ℓ < f y ∨ f y < ℓ ∧ ℓ < f x) :
    ∃ t ∈ Ioo x y, f t = ℓ := by
  have H : ℓ ∈ f '' Icc x y := by
    rcases h₁ with h | h
    · exact intermediate_value_Icc hxy.le hc ⟨h.1.le,h.2.le⟩
    · exact intermediate_value_Icc' hxy.le hc ⟨h.1.le,h.2.le⟩
  obtain ⟨t,ht,he⟩ := H
  have hTx : t ≠ x := by
    rintro rfl
    rcases h₁ with h | h
    · exact h.1.ne he
    · exact h.2.ne he.symm
  have hTy : t ≠ y := by
    rintro rfl
    rcases h₁ with h | h
    · exact h.2.ne he.symm
    · exact h.1.ne he
  exact ⟨t,⟨lt_of_le_of_ne ht.1 hTx.symm,lt_of_le_of_ne ht.2 hTy⟩,he⟩

theorem beta_central_unique_max {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 1/2 < x) (hxm : x < mean a b) :
    ∃ k ∈ Ioi (0:ℝ), deriv (fixedMeanCDF a b x) k = 0 ∧
      deriv (deriv (fixedMeanCDF a b x)) k < 0 ∧
      ∀ y ∈ Ioi (0:ℝ), y ≠ k → fixedMeanCDF a b x y < fixedMeanCDF a b x k ∧
        deriv (fixedMeanCDF a b x) y ≠ 0 := by
  let F := fixedMeanCDF a b x
  let l := 1-mean a b
  have hx₀ : 0 < x := (by norm_num : (0:ℝ)<1/2).trans hx
  have hx₁ : x < 1 := hxm.trans ((div_lt_one (add_pos ha hb)).2 (by linarith))
  have hba : b < a := by
    have H : 1/2 < mean a b := hx.trans hxm
    have h := (lt_div_iff₀ (add_pos ha hb)).1 H
    linarith
  have hc : ContinuousOn F (Ioi 0) := (fixedMeanCDF_analytic ha hb hx₀.le hx₁.le).continuousOn
  have hL : Tendsto F (𝓝[>] 0) (𝓝 l) := beta_tendsto_at_zero ha hb hx₀ hx₁
  have hR : Tendsto F atTop (𝓝 0) := beta_central_atTop_zero hb hba hx hxm
  have hE := beta_above_zero_limit_eventually ha hb hx hx₁
  have hpE : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y := self_mem_nhdsWithin
  obtain ⟨t,ht,hLt⟩ := (hpE.and hE).exists
  have ht₀ : 0 < t := ht
  obtain ⟨k,hk,hmax⟩ := positive_axis_max_of_end_limits hc hL hR ht₀ hLt
    (fixedMeanCDF_pos ha hb ht₀ hx₀ hx₁)
  have hk₀ : 0 < k := hk
  have hD : deriv F k = 0 := (hmax.isLocalMax (Ioi_mem_nhds hk₀)).deriv_eq_zero
  have hp := beta_central_stationary_level hb hba hx hxm hk₀ hD
  refine ⟨k,hk,hD,beta_central_critical_nondegenerate hb hba hx hxm hk₀ hD,?_⟩
  intro y hy hne
  have hlt : F y < F k := lt_of_le_of_ne (hmax hy) (fun hEq => hne (hp.2 y hy hEq))
  refine ⟨hlt,?_⟩
  intro hDy
  have hY := beta_central_stationary_level hb hba hx hxm hy hDy
  have hy₀ : 0 < F y := fixedMeanCDF_pos ha hb hy hx₀ hx₁
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨r,hr⟩ := eventually_atTop.1 (hR.eventually (Iio_mem_nhds hy₀))
    let s := max r k+1
    have hks : k < s := by dsimp [s]; linarith [le_max_right r k]
    have hsR : r ≤ s := by dsimp [s]; linarith [le_max_left r k]
    obtain ⟨u,hu,hU⟩ := intermediate_strict_value hks
      (hc.mono fun _ hh => hk₀.trans_le hh.1) (Or.inr ⟨hr s hsR,hlt⟩)
    exact (h.trans hu.1).ne (hY.2 u (hk₀.trans hu.1) hU).symm
  · obtain ⟨r,hr,hr'⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp
      (hL.eventually (Iio_mem_nhds hY.1))
    let s := min r k/2
    have hs : 0 < s := half_pos (lt_min hr hk₀)
    have hsk : s < k := by dsimp [s]; linarith [min_le_right r k]
    have hsr : s < r := by dsimp [s]; linarith [min_le_left r k]
    obtain ⟨u,hu,hU⟩ := intermediate_strict_value hsk
      (hc.mono fun _ hh => hs.trans_le hh.1) (Or.inl ⟨hr' ⟨hs,hsr⟩,hlt⟩)
    exact (hu.2.trans h).ne (hY.2 u (hs.trans hu.1) hU)


theorem fixed_beta_reflected_derivatives {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hx₁ : x ≤ 1) (k : ℝ) (hk : 0 < k) :
    deriv (fixedMeanCDF a b x) k = -deriv (fixedMeanCDF b a (1-x)) k ∧
    deriv (deriv (fixedMeanCDF a b x)) k = -deriv (deriv (fixedMeanCDF b a (1-x))) k := by
  let F := fixedMeanCDF a b x
  let G := fixedMeanCDF b a (1-x)
  have hA := fixedMeanCDF_analytic hb ha (sub_nonneg.mpr hx₁) (by linarith : 1-x≤1)
  have hEq (t : ℝ) (ht : 0 < t) : F t = 1-G t := by
    have h := betaCDF_reflection (mul_pos ht ha) (mul_pos ht hb) hx hx₁
    change F t+G t=1 at h
    linarith
  have hD (t : ℝ) (ht : 0 < t) : deriv F t = -deriv G t := by
    have he : (fun y => 1-G y) =ᶠ[𝓝 t] F := by
      filter_upwards [isOpen_Ioi.eventually_mem (show t ∈ Ioi (0:ℝ) from ht)] with y hy
      exact (hEq y hy).symm
    have h := (hasDerivAt_const t (1:ℝ)).sub (hA t ht).differentiableAt.hasDerivAt
    have h' := (h.congr_of_eventuallyEq he.symm).deriv
    simpa only [zero_sub] using h'
  refine ⟨hD k hk,?_⟩
  have he : (fun y => -deriv G y) =ᶠ[𝓝 k] deriv F := by
    filter_upwards [isOpen_Ioi.eventually_mem (show k ∈ Ioi (0:ℝ) from hk)] with y hy
    exact (hD y hy).symm
  have h := (hA k hk).deriv.differentiableAt.hasDerivAt.neg
  exact (h.congr_of_eventuallyEq he.symm).deriv

theorem beta_central_unique_min {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hxm : mean a b < x) (hx : x < 1/2) :
    ∃ k ∈ Ioi (0:ℝ), deriv (fixedMeanCDF a b x) k = 0 ∧
      0 < deriv (deriv (fixedMeanCDF a b x)) k ∧
      ∀ y ∈ Ioi (0:ℝ), y ≠ k → fixedMeanCDF a b x k < fixedMeanCDF a b x y ∧
        deriv (fixedMeanCDF a b x) y ≠ 0 := by
  have hx₀ : 0 < x := (div_pos ha (add_pos ha hb)).trans hxm
  have hx₁ : x < 1 := hx.trans (by norm_num)
  have hR : 1-x < mean b a := by rw [mean_reflect ha hb]; linarith
  obtain ⟨k,hk,hD,hDD,hU⟩ := beta_central_unique_max hb ha (x := 1-x) (by linarith) hR
  have hC := fixed_beta_reflected_derivatives ha hb hx₀.le hx₁.le k hk
  refine ⟨k,hk,by rw [hC.1,hD,neg_zero],by rw [hC.2]; exact neg_pos.mpr hDD,?_⟩
  intro y hy hne
  obtain ⟨hVal,hDer⟩ := hU y hy hne
  have h₁ := betaCDF_reflection (mul_pos hk ha) (mul_pos hk hb) hx₀.le hx₁.le
  have h₂ := betaCDF_reflection (mul_pos hy ha) (mul_pos hy hb) hx₀.le hx₁.le
  refine ⟨?_,?_⟩
  · unfold fixedMeanCDF at hVal ⊢
    linarith only [h₁,h₂,hVal]
  · rw [(fixed_beta_reflected_derivatives ha hb hx₀.le hx₁.le y hy).1]
    exact neg_ne_zero.mpr hDer

theorem published_beta_classification : PublishedBetaClassification := by
  intro a b x ha hb hx hx₁
  refine ⟨fixedMeanCDF_analytic ha hb hx.le hx₁.le,?_,?_,?_,?_,?_⟩
  · rintro ⟨h₁,h₂⟩; exact original_beta_left_exterior_all ha hb hx h₁ h₂
  · rintro ⟨h₁,h₂⟩; exact original_beta_right_exterior_all ha hb hx₁ h₁ h₂
  · intro hm hxH k hk
    subst x
    exact fixedMeanCDF_at_symmetric_midpoint ha hb hk hm
  · exact beta_central_unique_max ha hb
  · exact beta_central_unique_min ha hb

#print axioms beta_central_unique_max
#print axioms beta_central_unique_min
#print axioms published_beta_classification
end
end BetaTails
