import MathProofs.BetaCentralSigned

/-! Zero and stationary-root bounds for each level of the exact central beta tail. -/
namespace BetaTails
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

theorem beta_central_signed_neg_below {A z ℓ s : ℝ}
    (hA : 0 < A) (hℓ : 0 < ℓ) (hs : 0 < s) (hsz : s ≤ z) :
    betaCentralSigned A z ℓ s < 0 := by
  unfold betaCentralSigned betaCentralMarker
  rw [indicator_of_notMem (show s ∉ Ioi z from not_lt_of_ge hsz),zero_sub]
  exact mul_neg_of_pos_of_neg (beta_central_density_pos hA hs) (neg_neg_of_pos hℓ)

theorem beta_central_signed_one_switch {A z ℓ : ℝ}
    (hA : 1 < A) (hz : 0 < z) (hℓ : 0 < ℓ) (hle : ℓ ≤ referenceMean A) :
    (∀ᵐ s ∂levelVolume, laplaceCut (betaCentralSigned A z ℓ) z s ≤ 0) ∧
      (∀ s ∈ Ioo 0 z, laplaceCut (betaCentralSigned A z ℓ) z s < 0) := by
  have hA₀ := zero_lt_one.trans hA
  have H := beta_central_marker_two_regions hA hz
  have hN (s : ℝ) (hs : 0 < s) (h : s < z) :
      laplaceCut (betaCentralSigned A z ℓ) z s < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr h) (beta_central_signed_neg_below hA₀ hℓ hs h.le)
  refine ⟨?_,fun _ hs => hN _ hs.1 hs.2⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rcases lt_trichotomy s z with h | h | h
  · exact (hN s hs h).le
  · subst s; simp [laplaceCut]
  · have hp : 0 ≤ betaCentralSigned A z ℓ s :=
      mul_nonneg (beta_central_density_pos hA₀ hs).le (sub_nonneg.mpr (hle.trans (H.2.2.1 s h).le))
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hp

theorem beta_central_signed_two_switches {A z ℓ : ℝ}
    (hA : 1 < A) (hz : 0 < z) (hℓ : referenceMean A < ℓ) :
    (∀ k > 0, SignedLaplace (betaCentralSigned A z ℓ) k < 0) ∨
    ∃ d > z,
      (∀ᵐ s ∂levelVolume, laplaceCut (laplaceCut (betaCentralSigned A z ℓ) z) d s ≤ 0) ∧
      (∀ s ∈ Ioo 0 z, laplaceCut (laplaceCut (betaCentralSigned A z ℓ) z) d s < 0) := by
  have hA₀ := zero_lt_one.trans hA
  have hℓ₀ := (referenceMean_mem hA₀).1.trans hℓ
  let S := {s : ℝ | s ∈ Ioi z ∧ ℓ < betaCentralMarker A z s}
  by_cases hS : S.Nonempty
  · right
    have H := beta_central_marker_two_regions hA hz
    have hSbound : BddAbove S := by
      have hE : ∀ᶠ s in atTop, betaCentralMarker A z s < ℓ :=
        H.2.2.2.eventually (gt_mem_nhds hℓ)
      obtain ⟨m,hm⟩ := eventually_atTop.1 hE
      refine ⟨m,?_⟩
      intro s hs
      by_contra! h
      exact (hm s h.le).not_ge hs.2.le
    let d := sSup S
    have hdz : z < d := by
      obtain ⟨s,hs⟩ := hS
      exact hs.1.trans_le (le_csSup hSbound hs)
    have hbelow (s : ℝ) (hs : s ∈ Ioo z d) : ℓ < betaCentralMarker A z s := by
      obtain ⟨t,ht,hst⟩ := exists_lt_of_lt_csSup hS hs.2
      exact ht.2.trans (H.2.1 hs.1 ht.1 hst)
    have habove (s : ℝ) (hs : d < s) : betaCentralMarker A z s ≤ ℓ := by
      by_contra! h
      exact hs.not_ge (le_csSup hSbound (show s ∈ S from ⟨hdz.trans hs,h⟩))
    have hNeg (s : ℝ) (hs : s ∈ Ioo 0 z) :
        laplaceCut (laplaceCut (betaCentralSigned A z ℓ) z) d s < 0 := by
      exact mul_neg_of_pos_of_neg (sub_pos.mpr (hs.2.trans hdz))
        (mul_neg_of_pos_of_neg (sub_pos.mpr hs.2) (beta_central_signed_neg_below hA₀ hℓ₀ hs.1 hs.2.le))
    refine ⟨d,hdz,?_,hNeg⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rcases lt_trichotomy s z with hsz | hsz | hsz
    · exact (hNeg s ⟨hs,hsz⟩).le
    · subst s
      simp [laplaceCut]
    rcases lt_trichotomy s d with hsd | hsd | hsd
    · have hp : 0 ≤ betaCentralSigned A z ℓ s :=
        mul_nonneg (beta_central_density_pos hA₀ hs).le (sub_nonneg.mpr (hbelow s ⟨hsz,hsd⟩).le)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hsd.le)
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsz.le) hp)
    · subst s
      simp [laplaceCut]
    · have hp : betaCentralSigned A z ℓ s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (beta_central_density_pos hA₀ hs).le (sub_nonpos.mpr (habove s hsd))
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsd.le)
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hsz.le) hp)
  · left
    intro k hk
    apply signed_laplace_strict_neg (beta_central_signed_admissible hA₀ hz) hk le_rfl hz
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      by_cases hsz : s ≤ z
      · exact (beta_central_signed_neg_below hA₀ hℓ₀ hs hsz).le
      · have he : betaCentralMarker A z s ≤ ℓ := by
          by_contra! h
          exact hS ⟨s,lt_of_not_ge hsz,h⟩
        exact mul_nonpos_of_nonneg_of_nonpos (beta_central_density_pos hA₀ hs).le (sub_nonpos.mpr he)
    · intro s hs
      exact beta_central_signed_neg_below hA₀ hℓ₀ hs.1 hs.2.le

theorem beta_central_signed_root_bound {A z ℓ : ℝ}
    (hA : 1 < A) (hz : 0 < z) (hℓ : 0 < ℓ) :
    let L := SignedLaplace (betaCentralSigned A z ℓ)
    (∀ x y t, 0 < x → x < y → y < t → L x = 0 → L y = 0 → L t = 0 → False) ∧
    (∀ x y, 0 < x → 0 < y → L x = 0 → L y = 0 → deriv L x = 0 → x = y) ∧
    (∀ x, 0 < x → L x = 0 → deriv L x = 0 → deriv (deriv L) x < 0) ∧
    (ℓ ≤ referenceMean A → ∀ x y, 0 < x → 0 < y → L x = 0 → L y = 0 → x = y) := by
  have h := beta_central_signed_admissible (ℓ := ℓ) (zero_lt_one.trans hA) hz
  by_cases hle : ℓ ≤ referenceMean A
  · have ⟨hW,hS⟩ := beta_central_signed_one_switch hA hz hℓ hle
    refine ⟨?_,?_,?_,fun _ _ _ hx hy hX hY => laplace_one_switch_injective_roots h le_rfl hz hW hS hx hy hX hY⟩
    · intro x y t hx hxy _ hX hY _
      exact hxy.ne (laplace_one_switch_injective_roots h le_rfl hz hW hS hx (hx.trans hxy) hX hY)
    · intro x y hx hy hX hY _
      exact laplace_one_switch_injective_roots h le_rfl hz hW hS hx hy hX hY
    · intro x hx hX hD
      exact False.elim ((laplace_one_switch_root_simple h le_rfl hz hW hS hx hX).ne hD)
  · rcases beta_central_signed_two_switches hA hz (lt_of_not_ge hle) with hn | ⟨d,_,hW,hS⟩
    · exact ⟨fun x _ _ hx _ _ hX _ _ => (hn x hx).ne hX,
        fun x _ hx _ hX _ _ => False.elim ((hn x hx).ne hX),
        fun x hx hX _ => False.elim ((hn x hx).ne hX),fun he => False.elim (hle he)⟩
    · exact ⟨fun _ _ _ hx hxy hyt hX hY hT => laplace_two_switch_no_three_roots h le_rfl hz hW hS hx hxy hyt hX hY hT,
        fun _ _ hx hy hX hY hD => laplace_two_switch_stationary_root_unique h le_rfl hz hW hS hx hy hX hY hD,
        fun _ hx hX hD => laplace_two_switch_stationary_root_nondegenerate h le_rfl hz hW hS hx hX hD,
        fun he => False.elim (hle he)⟩

#print axioms beta_central_signed_root_bound
end
end BetaTails
