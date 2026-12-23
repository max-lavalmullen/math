import MathProofs.SequentialDyadicGapEndpointW33
import MathProofs.SequentialGapScaledW33

open scoped BigOperators
open Set MeasureTheory Filter
namespace MathProofs.SequentialRobustLearning
open DyadicBox
noncomputable section
set_option maxHeartbeats 1700000

theorem endpointGap_split {b w : ℝ} (hb : b ∈ Icc 0 (9/4))
    (hw : w ∈ Ioo 0 1) (hw₀ : 10/21 ≤ w) :
    |endpointGap w b - ∫ z in (0:ℝ)..6, gapWeightKernel b w 1 z| < (6:ℝ)/10^9 := by
  let f := fun z ↦ gapWeightKernel b w 1 z
  have hc : Continuous f := (shortGapKernel_continuous b w hw).comp
    (continuous_const.prodMk continuous_id)
  have hZ : (0:ℝ) ≤ 6 := by norm_num
  have hI := hc.intervalIntegrable (μ := volume) 0 6
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hZ).mp hI
  have hj : IntegrableOn f (Ioi 6) :=
    ((integrable_phi.const_mul (3/2)).restrict (s := Ioi (6:ℝ))).mono'
      hc.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (6:ℝ)))] with z hz
        simpa only [f, gapWeightKernel, Real.norm_eq_abs] using
          factoredGap_kernel_tail_bound hb hw hw₀ (right_mem_Icc.mpr zero_le_one) hz.le)
  have hs : Ioc (0:ℝ) 6 ∪ Ioi (6:ℝ) = Ioi 0 := by
    ext z
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hZ.trans_lt h
    · intro h
      exact (le_or_gt z 6).imp (fun hz ↦ ⟨h,hz⟩) id
  have hD : Disjoint (Ioc (0:ℝ) 6) (Ioi 6) :=
    Set.disjoint_left.mpr (fun x hx hy ↦ (not_lt_of_ge hx.2) hy)
  change |(∫ z in Ioi (0:ℝ), f z) - ∫ z in (0:ℝ)..6, f z| < _
  rw [←hs, setIntegral_union hD measurableSet_Ioi hi hj, intervalIntegral.integral_of_le hZ]
  rw [add_sub_cancel_left]
  exact factoredGap_short_tail hb hw hw₀ (right_mem_Icc.mpr zero_le_one)

theorem endpointGap_of_darboux {b w : ℝ} {B W : DyadicBox} {n : ℕ}
    (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1) (hw₀ : 10/21 ≤ w)
    (hB : B.Holds b) (hW : W.Holds w) (hn : 0 < n)
    (P : ℕ → DyadicBox)
    (hp : ∀ j < n, gapEndpointCell B W (weightPanelBox 6 n j) = some (P j)) :
    (panelStep 0 6 n * ∑ j ∈ Finset.range n, (P j).lower) - (6:ℝ)/10^9 < endpointGap w b ∧
      endpointGap w b < (panelStep 0 6 n * ∑ j ∈ Finset.range n, (P j).upper) + (6:ℝ)/10^9 := by
  let f := fun z ↦ gapWeightKernel b w 1 z
  have hc : Continuous f := (shortGapKernel_continuous b w hw).comp
    (continuous_const.prodMk continuous_id)
  have hZ : (0:ℝ) ≤ 6 := by norm_num
  have hi j (_ : j < n) := hc.intervalIntegrable (μ := volume) (panelPoint 0 6 n j) (panelPoint 0 6 n (j+1))
  have he (j : ℕ) (hj : j < n) (z : ℝ)
      (hz : z ∈ Icc (panelPoint 0 6 n j) (panelPoint 0 6 n (j+1))) : (P j).Holds (f z) :=
    gapEndpointCell_sound hB hW hw (weightPanelBox_sound hn (by simpa using hz)) (hp j hj)
  have hU := integral_le_darboux hZ hn hi (fun j ↦ (P j).upper)
    (fun j hj z hz ↦ (he j hj z hz).2)
  have hL := integral_le_darboux hZ hn (fun j hj ↦ (hi j hj).neg) (fun j ↦ -(P j).lower)
    (fun j hj z hz ↦ neg_le_neg (he j hj z hz).1)
  change (∫ z in (0:ℝ)..6, -f z) ≤ panelStep 0 6 n * ∑ j ∈ Finset.range n, -(P j).lower at hL
  rw [intervalIntegral.integral_neg,Finset.sum_neg_distrib,mul_neg] at hL
  have htail := (abs_lt.mp (endpointGap_split hb hw hw₀))
  constructor
  · linarith only [htail.1,hL]
  · linarith only [htail.2,hU]

theorem gapScaled_segment_intervalIntegrable {a b w : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hw : w ∈ Ioo 0 1) :
    IntervalIntegrable (fun s ↦ s * endpointGap w s) volume a b := by
  exact (gapScaled_intervalIntegrable ha hw).symm.trans
    (gapScaled_intervalIntegrable (ha.trans_le hab) hw)
#print axioms endpointGap_of_darboux
end
end MathProofs.SequentialRobustLearning
