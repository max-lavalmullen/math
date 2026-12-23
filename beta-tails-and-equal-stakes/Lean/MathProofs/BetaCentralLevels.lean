import MathProofs.BetaRightTailMass

/-! The exact positive-level representation for a central, reflected beta tail. -/
namespace BetaTails
open Set MeasureTheory
noncomputable section

def betaCentralDensity (A κ s : ℝ) :=
  leftMeanBranchDensity A κ 0 s + rightMeanBranchDensity A κ 0 s

def betaCentralFraction (A s : ℝ) := (1+meanOddsWeight A 0 s)⁻¹

def betaCentralMarker (A z : ℝ) := (Ioi z).indicator (betaCentralFraction A)

theorem beta_central_fraction_pos {A s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    0 < betaCentralFraction A s :=
  inv_pos.mpr (add_pos zero_lt_one (odds_weight_pos hA hs))

theorem beta_central_fraction_antitone {A : ℝ} (hA : 1 < A) :
    StrictAntiOn (betaCentralFraction A) (Ioi 0) := by
  intro x hx y hy hxy
  simpa only [betaCentralFraction,one_div] using
    one_div_lt_one_div_of_lt (add_pos zero_lt_one (odds_weight_pos (zero_lt_one.trans hA) hx))
    (add_lt_add_left (meanOddsWeight_strictMono hA.le (δ := 0) le_rfl (Or.inl hA) hx hy hxy) 1)

theorem beta_central_density_integrable {A κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) :
    Integrable (betaCentralDensity A κ) levelVolume := by
  have hβ : 0 < A*κ+0 := by simpa using mul_pos hA hκ
  exact (left_mean_branch_integrable (δ := 0) hA hκ hβ).add
    (right_mean_branch_integrable (δ := 0) hA hκ hβ)

theorem beta_central_density_pos {A κ s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    0 < betaCentralDensity A κ s :=
  add_pos (leftBranch_pos hA hs) (rightBranch_pos hA hs)

theorem beta_central_fraction_times_density {A κ s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    betaCentralFraction A s * betaCentralDensity A κ s = rightMeanBranchDensity A κ 0 s := by
  have hp : 0 < 1+meanOddsWeight A 0 s := add_pos zero_lt_one (odds_weight_pos hA hs)
  unfold betaCentralFraction betaCentralDensity
  rw [branch_odds_identity hA hs]
  field_simp [hp.ne']
  <;> ring

theorem beta_central_marked_integral {A κ z : ℝ} (hA : 0 < A) (hz : 0 < z) :
    (∫ s, betaCentralMarker A z s * betaCentralDensity A κ s ∂levelVolume) =
      ∫ s in Ioi z, rightMeanBranchDensity A κ 0 s := by
  have he : (∫ s, (Ioi z).indicator (rightMeanBranchDensity A κ 0) s ∂levelVolume) =
      ∫ s in Ioi z, rightMeanBranchDensity A κ 0 s := by
    rw [integral_indicator measurableSet_Ioi,levelVolume,Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr (show Ioi z ⊆ Ioi (0:ℝ) from fun _ hs => hz.trans hs)]
  rw [← he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  by_cases hsz : s ∈ Ioi z
  · simpa [betaCentralMarker,hsz] using beta_central_fraction_times_density (κ := κ) hA hs
  · simp [betaCentralMarker,hsz]

theorem beta_central_mass {A κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) :
    (∫ s, betaCentralDensity A κ s ∂levelVolume) =
      (∫ s in Ioi (0:ℝ), leftMeanBranchDensity A κ 0 s)+
      (∫ s in Ioi (0:ℝ), rightMeanBranchDensity A κ 0 s) := by
  have hβ : 0 < A*κ+0 := by simpa using mul_pos hA hκ
  unfold betaCentralDensity
  exact integral_add (left_mean_branch_integrable hA hκ hβ)
    (right_mean_branch_integrable hA hκ hβ)

theorem beta_reflected_central_formula {a b x k : ℝ}
    (hb : 0 < b) (hba : b < a) (hk : 0 < k)
    (hx : 1/2 < x) (hxm : x < mean a b) :
    let A := a/b
    let z := rightLevel A ((1-x)/referenceMean A-1)
    fixedMeanCDF a b x k =
      (∫ s, betaCentralMarker A z s * betaCentralDensity A (k*b) s ∂levelVolume) /
      (∫ s, betaCentralDensity A (k*b) s ∂levelVolume) := by
  let A := a/b
  let m := referenceMean A
  let v := (1-x)/m-1
  have ha := hb.trans hba
  have hA : 0 < A := div_pos ha hb
  have hm : m ∈ Ioo 0 1 := referenceMean_mem hA
  have hm' : m = 1-mean a b := by
    rw [show m=mean b a from referenceMean_eq_mean hb ha]
    unfold mean
    rw [add_comm b a]
    field_simp [(add_pos ha hb).ne']
    <;> ring
  have hx' : x < 1 := hxm.trans (by
    unfold mean
    exact (div_lt_one (add_pos ha hb)).2 (by linarith))
  have hv₁ : 0 < v := by
    have H : 1 < (1-x)/m := (lt_div_iff₀ hm.1).2 (by rw [one_mul,hm']; linarith)
    exact sub_pos.mpr H
  have hv₂ : v < A := by
    have H : (1-x)/m < 1+A := (div_lt_iff₀ hm.1).2 (by
      rw [mul_comm (1+A),show m*(1+A)=1 from referenceMean_mul_width hA]
      linarith)
    dsimp [v]
    linarith
  have hv : v ∈ Ioo 0 A := ⟨hv₁,hv₂⟩
  have hZ : rightLevel A v ∈ Ioi (0:ℝ) := by
    rw [← rightLevel_image hA]
    exact ⟨v,hv,rfl⟩
  have he : m*(1+v) = 1-x := by
    dsimp [v]
    rw [show 1+((1-x)/m-1)=(1-x)/m by ring,mul_comm,div_mul_cancel₀ _ hm.1.ne']
  have hβ : A*(k*b)+0 = k*a := by unfold A; field_simp [hb.ne']; ring
  have H := upper_shifted_cdf_as_level_fraction hA (mul_pos hk hb) (δ := 0)
    (by rw [hβ]; exact mul_pos hk ha) hv
  rw [hβ,show referenceMean A*(1+v)=1-x from he] at H
  have hReflection := betaCDF_reflection (mul_pos hk ha) (mul_pos hk hb) (by linarith) hx'.le
  change betaCDF (k*a) (k*b) x =
    (∫ s, betaCentralMarker A (rightLevel A v) s * betaCentralDensity A (k*b) s ∂levelVolume) /
    (∫ s, betaCentralDensity A (k*b) s ∂levelVolume)
  rw [beta_central_marked_integral hA hZ,beta_central_mass hA (mul_pos hk hb),← H]
  linarith only [hReflection]

#print axioms beta_central_fraction_antitone
#print axioms beta_reflected_central_formula
end
end BetaTails
