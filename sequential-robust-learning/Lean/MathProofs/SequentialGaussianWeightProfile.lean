import MathProofs.SequentialGaussianWeightEndpoints

/-! The globally unique equalizing weight varies continuously with positive strength.
The two-contact stationary point can therefore be isolated by two derivative signs. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 400000

def contactDifference (b w : ℝ) := J b b w - J 0 b w

theorem contactDifference_strictAntiOn {b : ℝ} (hb : 0 < b) :
    StrictAntiOn (contactDifference b) (Ioo 0 1) := by
  intro w hw v hv h
  obtain ⟨h₁,h₂⟩ := gaussian_contact_risks_strict_weight hb hw hv h
  exact sub_lt_sub h₂ h₁

theorem continuousAt_contactDifference (p : ℝ × ℝ) (hw : p.2 ∈ Ioo 0 1) :
    ContinuousAt (fun q : ℝ × ℝ ↦ contactDifference q.1 q.2) p := by
  let f : ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ (q.1,q.1,q.2)
  let g : ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ (0,q.1,q.2)
  have hf : Continuous f := continuous_fst.prodMk (continuous_fst.prodMk continuous_snd)
  have hg : Continuous g := continuous_const.prodMk (continuous_fst.prodMk continuous_snd)
  have h₁ := ContinuousAt.comp (f := f) (x := p) (continuousAt_J_parameters (f p) hw) hf.continuousAt
  have h₂ := ContinuousAt.comp (f := g) (x := p) (continuousAt_J_parameters (g p) hw) hg.continuousAt
  exact h₁.sub h₂

def equalizerWeight (b : Ioi (0:ℝ)) : ℝ :=
  Classical.choose (ExistsUnique.exists (gaussian_contactEqualizer_existsUnique b.property))

theorem equalizerWeight_spec (b : Ioi (0:ℝ)) :
    equalizerWeight b ∈ Ioo 0 1 ∧ contactDifference b (equalizerWeight b) = 0 := by
  have h := Classical.choose_spec (ExistsUnique.exists (gaussian_contactEqualizer_existsUnique b.property))
  exact ⟨h.1,sub_eq_zero.mpr h.2⟩

theorem continuous_equalizerWeight : Continuous equalizerWeight := by
  refine continuous_iff_continuousAt.mpr (fun b ↦ ?_)
  apply tendsto_order.mpr
  constructor
  · intro u hu
    let v := (max 0 u + equalizerWeight b)/2
    have hs := equalizerWeight_spec b
    have hm : max 0 u < equalizerWeight b := max_lt hs.1.1 hu
    have hv : v ∈ Ioo 0 1 := ⟨by dsimp [v]; linarith [le_max_left (0:ℝ) u,hs.1.1],
      by dsimp [v]; linarith [hs.1.2]⟩
    have huv : u < v := (le_max_right (0:ℝ) u).trans_lt (by dsimp [v]; linarith)
    have hbv : v < equalizerWeight b := by dsimp [v]; linarith
    have hpos : 0 < contactDifference b v := by
      have h := contactDifference_strictAntiOn b.property hv hs.1 hbv
      rwa [hs.2] at h
    let f : Ioi (0:ℝ) → ℝ × ℝ := fun t ↦ (t,v)
    have hf : Continuous f := continuous_subtype_val.prodMk continuous_const
    have hc := ContinuousAt.comp (f := f) (x := b) (continuousAt_contactDifference (f b) hv) hf.continuousAt
    have hE := hc.eventually (isOpen_Ioi.mem_nhds (show contactDifference b v ∈ Ioi 0 from hpos))
    filter_upwards [hE] with t ht
    change 0 < contactDifference t v at ht
    apply huv.trans
    by_contra! h
    rcases lt_or_eq_of_le h with h | h
    · have h' := contactDifference_strictAntiOn t.property (equalizerWeight_spec t).1 hv h
      rw [(equalizerWeight_spec t).2] at h'
      exact (not_lt_of_ge (le_of_lt ht)) h'
    · simpa [← h,(equalizerWeight_spec t).2] using ht
  · intro u hu
    let v := (min 1 u + equalizerWeight b)/2
    have hs := equalizerWeight_spec b
    have hm : equalizerWeight b < min 1 u := lt_min hs.1.2 hu
    have hv : v ∈ Ioo 0 1 := ⟨by dsimp [v]; linarith [hs.1.1],
      by dsimp [v]; linarith [min_le_left (1:ℝ) u,hs.1.2]⟩
    have hvu : v < u := (by dsimp [v]; linarith : v < min 1 u).trans_le (min_le_right (1:ℝ) u)
    have hbv : equalizerWeight b < v := by dsimp [v]; linarith
    have hneg : contactDifference b v < 0 := by
      have h := contactDifference_strictAntiOn b.property hs.1 hv hbv
      rwa [hs.2] at h
    let f : Ioi (0:ℝ) → ℝ × ℝ := fun t ↦ (t,v)
    have hf : Continuous f := continuous_subtype_val.prodMk continuous_const
    have hc := ContinuousAt.comp (f := f) (x := b) (continuousAt_contactDifference (f b) hv) hf.continuousAt
    have hE := hc.eventually (isOpen_Iio.mem_nhds (show contactDifference b v ∈ Iio 0 from hneg))
    filter_upwards [hE] with t ht
    change contactDifference t v < 0 at ht
    apply lt_trans _ hvu
    by_contra! h
    rcases lt_or_eq_of_le h with h | h
    · have h' := contactDifference_strictAntiOn t.property hv (equalizerWeight_spec t).1 h
      rw [(equalizerWeight_spec t).2] at h'
      exact (not_lt_of_ge (le_of_lt ht)) h'
    · simpa [h,(equalizerWeight_spec t).2] using ht

def contactSlope (b : Ioi (0:ℝ)) : ℝ :=
  deriv (fun a ↦ J a b (equalizerWeight b)) b

theorem continuous_contactSlope : Continuous contactSlope := by
  refine continuous_iff_continuousAt.mpr (fun b ↦ ?_)
  have hEq : contactSlope = fun t : Ioi (0:ℝ) ↦ integratedSaddleJet 1 t t (equalizerWeight t) := by
    funext t
    exact (hasDerivAt_J_eval t t (equalizerWeight t) (equalizerWeight_spec t).1).deriv
  rw [hEq]
  have hc := continuousAt_integratedSaddleJet_parameters 1 ((b:ℝ),(b:ℝ),equalizerWeight b)
    (equalizerWeight_spec b).1
  have hV : Continuous (fun t : Ioi (0:ℝ) ↦ ((t:ℝ),(t:ℝ),equalizerWeight t)) :=
    continuous_subtype_val.prodMk (continuous_subtype_val.prodMk continuous_equalizerWeight)
  let f : Ioi (0:ℝ) → ℝ × ℝ × ℝ := fun t ↦ (t,t,equalizerWeight t)
  exact ContinuousAt.comp (f := f) (x := b) hc hV.continuousAt

theorem stationary_equalizer_exists {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hle : lo ≤ hi)
    (hs₀ : 0 < contactSlope ⟨lo,hlo⟩) (hs₁ : contactSlope ⟨hi,hhi⟩ < 0) :
    ∃ b ∈ Ioo lo hi, ∃ w ∈ Ioo (0:ℝ) 1, rootEquations b w := by
  let G := fun b : ℝ ↦ if h : 0 < b then contactSlope ⟨b,h⟩ else 0
  have hG : ContinuousOn G (Icc lo hi) := by
    apply continuousOn_iff_continuous_restrict.mpr
    let f : Icc lo hi → Ioi (0:ℝ) := fun t ↦ ⟨t,hlo.trans_le t.property.1⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    convert continuous_contactSlope.comp hf using 1
    funext t
    exact dif_pos (hlo.trans_le t.property.1)
  have g₀ : 0 < G lo := by simpa only [G,dif_pos hlo] using hs₀
  have g₁ : G hi < 0 := by simpa only [G,dif_pos hhi] using hs₁
  obtain ⟨b,hb,hE⟩ := intermediate_value_Icc' hle hG
    (show (0:ℝ) ∈ Icc (G hi) (G lo) from ⟨g₁.le,g₀.le⟩)
  have hbpos : 0 < b := hlo.trans_le hb.1
  have hb₀ : lo < b := lt_of_le_of_ne hb.1 (fun h ↦ g₀.ne' (by rw [h]; exact hE))
  have hb₁ : b < hi := lt_of_le_of_ne hb.2 (fun h ↦ g₁.ne (by rw [← h]; exact hE))
  have hSlope : contactSlope ⟨b,hbpos⟩ = 0 := by simpa only [G,dif_pos hbpos] using hE
  have hw := equalizerWeight_spec ⟨b,hbpos⟩
  exact ⟨b,⟨hb₀,hb₁⟩,_,hw.1,sub_eq_zero.mp hw.2,hSlope⟩

theorem equalizerWeight_between (b : Ioi (0:ℝ)) {l r : ℝ}
    (hl : l ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1)
    (hs₀ : 0 < contactDifference b l) (hs₁ : contactDifference b r < 0) :
    equalizerWeight b ∈ Ioo l r := by
  obtain ⟨hw,he⟩ := equalizerWeight_spec b
  constructor
  · by_contra! h
    rcases lt_or_eq_of_le h with h | h
    · have hp := contactDifference_strictAntiOn b.property hw hl h
      rw [he] at hp
      exact (not_lt_of_ge hs₀.le) hp
    · rw [← h,he] at hs₀
      exact (lt_irrefl 0) hs₀
  · by_contra! h
    rcases lt_or_eq_of_le h with h | h
    · have hp := contactDifference_strictAntiOn b.property hr hw h
      rw [he] at hp
      exact (not_lt_of_ge hs₁.le) hp
    · rw [h,he] at hs₁
      exact (lt_irrefl 0) hs₁

theorem gaussian_contactSlope_at_zero_neg {b w : ℝ} (hb : 0 < b) (hw : w ∈ Ioo 0 1) :
    deriv (fun a ↦ J a b w) 0 < 0 := by
  rw [(hasDerivAt_J_eval 0 b w hw).deriv]
  have hK (s z : ℝ) (hs : 0 < s) (hz : 0 < z) :
      saddleLossKernel 1 0 b w (s,z) < 0 := by
    let v := (w+1)/2
    have hv : v ∈ Ioo 0 1 := ⟨by dsimp [v]; linarith [hw.1],by dsimp [v]; linarith [hw.2]⟩
    have hwv : w < v := by dsimp [v]; linarith [hw.2]
    have hp := (saddleForecast_between_oracles hb hs hz hw hv hwv).1
    have hφ := phi_pos z
    have hq : 0 < Real.sqrt s*z := mul_pos (Real.sqrt_pos.2 hs) hz
    have he : saddleLossKernel 1 0 b w (s,z) = -(phi z*(Real.sqrt s*z)*saddleForecast b w s z) := by
      norm_num [saddleLossKernel,lossJet₁,observationJet₀,observationJet₁,shiftedPhi₁,shiftedPhi,
        oracleJet₀,oracleJet₁]
      ring
    rw [he]
    exact neg_neg_of_pos (mul_pos (mul_pos hφ hq) hp)
  have h : ∀ᵐ p ∂gaussianRiskWindow, saddleLossKernel 1 0 b w p < (fun _ ↦ (0:ℝ)) p := by
    filter_upwards [gaussianRiskWindow_date,gaussianRiskWindow_observation_ne_zero] with ⟨s,z⟩ hs hz
    rcases lt_or_gt_of_ne hz with h | h
    · simpa only [saddleLossKernel_even] using hK s (-z) hs.1 (neg_pos.mpr h)
    · exact hK s z hs.1 h
  have hi := window_integral_lt (integrable_saddleLossKernel 1 0 b w hw) (integrable_zero _ _ _) h
  simpa [integratedSaddleJet] using hi

#print axioms equalizerWeight_between
#print axioms gaussian_contactSlope_at_zero_neg
#print axioms continuous_equalizerWeight
#print axioms continuous_contactSlope
#print axioms stationary_equalizer_exists
end
end MathProofs.SequentialRobustLearning
