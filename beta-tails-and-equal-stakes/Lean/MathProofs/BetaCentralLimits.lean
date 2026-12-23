import MathProofs.BetaCentralLevels

/-! Endpoint limits and the sign shape of the central-level marker. -/
namespace BetaTails
open Set Filter
open scoped Topology
noncomputable section

theorem leftAtLevel_tendsto_atTop {A : ℝ} (hA : 0 < A) :
    Tendsto (leftAtLevel A) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    let u := (max x 0+1)/2
    have hx' : max x 0 < 1 := max_lt hx zero_lt_one
    have hu : u ∈ Ioo (0:ℝ) 1 := ⟨by dsimp [u]; linarith [le_max_right x (0:ℝ)],by dsimp [u]; linarith⟩
    have hxu : x < u := by dsimp [u]; linarith [le_max_left x (0:ℝ)]
    have hp : leftLevel A u ∈ Ioi (0:ℝ) := by
      rw [← leftLevel_image hA]
      exact ⟨u,hu,rfl⟩
    filter_upwards [eventually_gt_atTop (leftLevel A u)] with s hs
    have H := leftAtLevel_strictMono hA hp (hp.trans hs) hs
    rw [leftAtLevel_leftLevel hA hu] at H
    exact hxu.trans H
  · intro x hx
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact (leftAtLevel_spec hA hs).1.2.trans hx

theorem rightAtLevel_tendsto_atTop {A : ℝ} (hA : 0 < A) :
    Tendsto (rightAtLevel A) atTop (𝓝 A) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    let v := (max x 0+A)/2
    have hx' : max x 0 < A := max_lt hx hA
    have hv : v ∈ Ioo (0:ℝ) A :=
      ⟨by dsimp [v]; linarith [le_max_right x (0:ℝ)],by dsimp [v]; linarith⟩
    have hxv : x < v := by dsimp [v]; linarith [le_max_left x (0:ℝ)]
    have hp : rightLevel A v ∈ Ioi (0:ℝ) := by
      rw [← rightLevel_image hA]
      exact ⟨v,hv,rfl⟩
    filter_upwards [eventually_gt_atTop (rightLevel A v)] with s hs
    have H := rightAtLevel_strictMono hA hp (hp.trans hs) hs
    rw [rightAtLevel_rightLevel hA hv] at H
    exact hxv.trans H
  · intro x hx
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact (rightAtLevel_spec hA hs).1.2.trans hx

theorem beta_central_fraction_floor {A s : ℝ} (hA : 1 < A) (hs : 0 < s) :
    referenceMean A < betaCentralFraction A s := by
  have hA₀ := zero_lt_one.trans hA
  have ⟨hu,hu'⟩ := leftAtLevel_spec hA₀ hs
  have ⟨hv,hv'⟩ := rightAtLevel_spec hA₀ hs
  have H := (matched_slope_bound hA hu.1 hu.2 hv.1 hv.2 (hu'.trans hv'.symm)).2
  have hp : 0 < 1+rightAtLevel A s/leftAtLevel A s :=
    add_pos zero_lt_one (div_pos hv.1 hu.1)
  unfold betaCentralFraction meanOddsWeight referenceMean
  simpa [Real.rpow_zero,one_div,add_comm] using
    one_div_lt_one_div_of_lt hp (add_lt_add_left H 1)

theorem beta_central_marker_tendsto_atTop {A z : ℝ} (hA : 0 < A) :
    Tendsto (betaCentralMarker A z) atTop (𝓝 (referenceMean A)) := by
  have H : Tendsto (fun s => rightAtLevel A s / leftAtLevel A s) atTop (𝓝 (A/1)) :=
    (rightAtLevel_tendsto_atTop hA).div (leftAtLevel_tendsto_atTop hA) one_ne_zero
  have H' : Tendsto (fun s => 1+rightAtLevel A s / leftAtLevel A s) atTop (𝓝 (1+A)) := by
    simpa only [div_one] using tendsto_const_nhds.add H
  have H'' := H'.inv₀ (show 1+A ≠ 0 by positivity)
  have he : (fun s => (1+rightAtLevel A s / leftAtLevel A s)⁻¹) =ᶠ[atTop]
      betaCentralMarker A z := by
    filter_upwards [eventually_gt_atTop z] with s hs
    have hs' : s ∈ Ioi z := hs
    simp [betaCentralMarker,hs',betaCentralFraction,meanOddsWeight]
  have h := H''.congr' he
  simpa only [referenceMean,one_div,add_comm] using h

theorem beta_central_marker_two_regions {A z : ℝ} (hA : 1 < A) (hz : 0 < z) :
    (∀ s ≤ z, betaCentralMarker A z s = 0) ∧
    StrictAntiOn (betaCentralMarker A z) (Ioi z) ∧
    (∀ s > z, referenceMean A < betaCentralMarker A z s) ∧
    Tendsto (betaCentralMarker A z) atTop (𝓝 (referenceMean A)) := by
  refine ⟨?_,?_,?_,beta_central_marker_tendsto_atTop (zero_lt_one.trans hA)⟩
  · intro s hs
    exact indicator_of_notMem (show s ∉ Ioi z from not_lt_of_ge hs) _
  · intro x hx y hy hxy
    rw [betaCentralMarker,indicator_of_mem hx,indicator_of_mem hy]
    exact beta_central_fraction_antitone hA (hz.trans hx) (hz.trans hy) hxy
  · intro s hs
    rw [betaCentralMarker,indicator_of_mem (show s ∈ Ioi z from hs)]
    exact beta_central_fraction_floor hA (hz.trans hs)

#print axioms beta_central_marker_two_regions
end
end BetaTails
