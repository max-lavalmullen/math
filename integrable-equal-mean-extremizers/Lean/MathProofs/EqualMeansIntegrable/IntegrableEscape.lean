import MathProofs.EqualMeansIntegrable.IntegrableExtremizers
namespace OrderValue
open MeasureTheory Filter Topology
noncomputable section

def upperShoulder : ℝ := 1+equalFrontierC/(2+equalFrontierC)/2

def intTailProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (r : ℝ) := ∫ ω, if r<X ω then (1:ℝ) else 0 ∂P

def intTailMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (r : ℝ) := ∫ ω, if r<X ω then X ω else 0 ∂P

def clip (r x : ℝ) := min (max x 0) r

theorem clip_lipschitz (r : ℝ) : ∀ s t, |clip r s-clip r t|≤|s-t| := by
  intro s t
  unfold clip
  have K := abs_min_sub_min_le_max (max s 0) r (max t 0) r
  simp only [sub_self,abs_zero,max_eq_left (abs_nonneg (max s 0-max t 0))] at K
  exact K.trans (abs_max_sub_max_le_abs s t 0)

theorem clip_bounds {r : ℝ} (hr : 0≤r) (x : ℝ) : 0≤clip r x ∧ clip r x≤r :=
  ⟨le_min (le_max_right _ _) hr,min_le_right _ _⟩

theorem upperShoulder_range : 1≤upperShoulder ∧ upperShoulder<2 := by
  have c0 : 0<equalFrontierC := by linarith [equalFrontier_c_range.1]
  have den : 0<2+equalFrontierC := by linarith
  have h : equalFrontierC/(2+equalFrontierC)<1 := (div_lt_iff₀ den).2 (by linarith)
  have h0 := div_nonneg c0.le den.le
  unfold upperShoulder
  constructor <;> linarith

theorem intTailProb_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hm : Measurable X) (r : ℝ) :
    Integrable (fun ω => if r<X ω then (1:ℝ) else 0) P := by
  exact (integrable_const (1:ℝ)).indicator (measurableSet_lt measurable_const hm)

theorem high_bulk_fixed_tail_prob {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ)
    (hz : ∀ i, Measurable (Z i)) (iz : ∀ i, Integrable (Z i) P)
    (lim : ∀ f : ℝ → ℝ, (∀ s t, |f s-f t|≤|s-t|) → (∀ s, |f s|≤1) →
      Tendsto (fun i => ∫ ω,f (Z i ω) ∂P) atTop
      (𝓝 (equalFrontierC*f 0+(1-equalFrontierC)*f upperShoulder)))
    {r : ℝ} (hr : upperShoulder<r) :
    Tendsto (fun i => intTailProb P (Z i) r) atTop (𝓝 0) := by
  let d := min 1 (r-upperShoulder)
  have dp : 0<d := lt_min (by norm_num) (sub_pos.mpr hr)
  have d1 : d≤1 := min_le_left _ _
  let f := fun x => clip d (x-upperShoulder)
  have lip (x y : ℝ) : |f x-f y|≤|x-y| := by
    simpa only [sub_sub_sub_cancel_right] using clip_lipschitz d (x-upperShoulder) (y-upperShoulder)
  have bounded (x : ℝ) : |f x|≤1 := by
    rw [abs_of_nonneg (clip_bounds dp.le _).1]
    exact (clip_bounds dp.le _).2.trans d1
  have f0 : f 0=0 := by
    unfold f clip
    rw [max_eq_right (by linarith [upperShoulder_range.1] : 0-upperShoulder≤0),min_eq_left dp.le]
  have fS : f upperShoulder=0 := by simp [f,clip,min_eq_left dp.le]
  have T := lim f lip bounded
  rw [f0,fS,mul_zero,mul_zero,add_zero] at T
  have T' : Tendsto (fun i => (∫ ω,f (Z i ω) ∂P)/d) atTop (𝓝 0) := by
    simpa only [zero_div] using T.div_const d
  apply squeeze_zero _ _ T'
  · intro i
    exact integral_nonneg (fun ω => by split_ifs <;> norm_num)
  · intro i
    have H := integral_mono (intTailProb_integrable P (hz i) r)
      (lipschitz_test_integrable P (hz i) (iz i) f lip |>.div_const d) (fun ω => ?_)
    · simpa only [integral_div] using H
    · by_cases h : r<Z i ω
      · have d2 : d≤r-upperShoulder := min_le_right _ _
        have M : d≤max (Z i ω-upperShoulder) 0 :=
          (d2.trans (sub_le_sub_right h.le _)).trans (le_max_left _ _)
        simp only [if_pos h,f,clip,min_eq_right M,div_self dp.ne',le_rfl]
      · simp only [if_neg h]
        exact div_nonneg (clip_bounds dp.le _).1 dp.le

theorem high_bulk_truncated_mean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ)
    (lim : ∀ f : ℝ → ℝ, (∀ s t, |f s-f t|≤|s-t|) → (∀ s, |f s|≤1) →
      Tendsto (fun i => ∫ ω,f (Z i ω) ∂P) atTop
      (𝓝 (equalFrontierC*f 0+(1-equalFrontierC)*f upperShoulder)))
    {R : ℝ} (hR : 2≤R) :
    Tendsto (fun i => ∫ ω,clip R (Z i ω) ∂P) atTop (𝓝 ((1-equalFrontierC)*upperShoulder)) := by
  have R0 : 0<R := by linarith
  let f := fun x => clip R x/R
  have lip (x y : ℝ) : |f x-f y|≤|x-y| := by
    unfold f
    rw [←sub_div,abs_div,abs_of_nonneg R0.le]
    apply (div_le_iff₀ R0).2
    exact (clip_lipschitz R x y).trans (by nlinarith only [mul_nonneg (abs_nonneg (x-y)) (show 0≤R-1 by linarith)])
  have bounded (x : ℝ) : |f x|≤1 := by
    unfold f
    rw [abs_div,abs_of_nonneg (clip_bounds R0.le x).1,abs_of_nonneg R0.le]
    exact (div_le_iff₀ R0).2 (by simpa using (clip_bounds R0.le x).2)
  have f0 : f 0=0 := by simp [f,clip,min_eq_left R0.le]
  have fS : f upperShoulder=upperShoulder/R := by
    unfold f clip
    rw [max_eq_left (by linarith [upperShoulder_range.1] : 0≤upperShoulder),
      min_eq_left (by linarith [upperShoulder_range.2] : upperShoulder≤R)]
  have T := lim f lip bounded
  rw [f0,fS,mul_zero,zero_add] at T
  simp only [f,integral_div] at T
  have U := T.mul_const R
  simpa only [div_mul_cancel₀ _ R0.ne',mul_div_assoc,mul_assoc] using U

theorem high_bulk_fixed_tail_escape {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ)
    (hz : ∀ i, Measurable (Z i)) (iz : ∀ i, Integrable (Z i) P)
    (pz : ∀ i ω, 0≤Z i ω) (mz : ∀ i, ∫ ω,Z i ω ∂P=1)
    (lim : ∀ f : ℝ → ℝ, (∀ s t, |f s-f t|≤|s-t|) → (∀ s, |f s|≤1) →
      Tendsto (fun i => ∫ ω,f (Z i ω) ∂P) atTop
      (𝓝 (equalFrontierC*f 0+(1-equalFrontierC)*f upperShoulder)))
    {R : ℝ} (hR : 2≤R) :
    Tendsto (fun i => intTailMean P (Z i) R) atTop (𝓝 ((19-2*Real.sqrt 34)/10)) := by
  have R0 : 0≤R := by linarith
  have T := high_bulk_fixed_tail_prob P Z hz iz lim (show upperShoulder<R by linarith [upperShoulder_range.2])
  have M := high_bulk_truncated_mean P Z lim hR
  have C : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have L := (C.sub M).add (T.const_mul R)
  have eq (i : ℕ) : intTailMean P (Z i) R =
      1-(∫ ω,clip R (Z i ω) ∂P)+R*intTailProb P (Z i) R := by
    unfold intTailMean intTailProb
    have K (ω : Ω) : (if R<Z i ω then Z i ω else 0)=
        Z i ω-clip R (Z i ω)+R*(if R<Z i ω then 1 else 0) := by
      unfold clip
      rw [max_eq_left (pz i ω)]
      by_cases h : R<Z i ω
      · rw [if_pos h,if_pos h,min_eq_right h.le]; ring
      · rw [if_neg h,if_neg h,min_eq_left (le_of_not_gt h)]; ring
    simp only [K]
    have F := lipschitz_test_integrable P (hz i) (iz i) (clip R) (clip_lipschitz R)
    have G := intTailProb_integrable P (hz i) R
    have H : Integrable (fun ω => Z i ω-clip R (Z i ω)) P := (iz i).sub F
    have J : Integrable (fun ω => R*(if R<Z i ω then (1:ℝ) else 0)) P := G.const_mul R
    rw [integral_add H J,integral_sub (iz i) F,integral_const_mul,mz i]
  have limitEq : 1-(1-equalFrontierC)*upperShoulder+R*0=(19-2*Real.sqrt 34)/10 := by
    rw [mul_zero,add_zero,←equal_sharp_escape_mass_closed]
    unfold equalSharpEscapeMass upperShoulder
    ring
  rw [limitEq] at L
  simpa only [←eq] using L

theorem middle_continuation_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (lim : ∀ f : ℝ → ℝ, (∀ s t, |f s-f t|≤|s-t|) →
      Tendsto (fun i => ∫ ω,f (Y i ω) ∂P) atTop
      (𝓝 (equalFrontierC/(2+equalFrontierC)*f 0+(1-equalFrontierC/(2+equalFrontierC))*f (1+equalFrontierC/2)))) :
    Tendsto (fun i => integralStage P (Y i) 1) atTop
      (𝓝 (1+equalFrontierC/(2+equalFrontierC))) := by
  have C0 : 0<equalFrontierC := by linarith [equalFrontier_c_range.1]
  have C1 : 0<2+equalFrontierC := by linarith
  have T := lim (fun x => max x 1) (fun s t => abs_max_sub_max_le_abs s t 1)
  simp only [max_eq_right (by norm_num : (0:ℝ)≤1),max_eq_left (by linarith : 1≤1+equalFrontierC/2),mul_one] at T
  have E : equalFrontierC/(2+equalFrontierC)+(1-equalFrontierC/(2+equalFrontierC))*(1+equalFrontierC/2)=
      1+equalFrontierC/(2+equalFrontierC) := by
    field_simp [C1.ne']; ring
  rw [E] at T
  exact T

theorem intTailProb_antitone {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hm : Measurable X) :
    Antitone (intTailProb P X) := by
  intro s t H
  exact integral_mono (intTailProb_integrable P hm t) (intTailProb_integrable P hm s)
    (fun ω => by
      by_cases h : t<X ω
      · rw [if_pos h,if_pos (lt_of_le_of_lt H h)]
      · rw [if_neg h]; split_ifs <;> norm_num)

theorem high_bulk_moving_tail_prob {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (Y : ℕ → Ω → ℝ) (Z : ℕ → Ξ → ℝ)
    (hz : ∀ i, Measurable (Z i)) (iz : ∀ i, Integrable (Z i) Q)
    (limY : ∀ f : ℝ → ℝ, (∀ s t, |f s-f t|≤|s-t|) →
      Tendsto (fun i => ∫ ω,f (Y i ω) ∂P) atTop
      (𝓝 (equalFrontierC/(2+equalFrontierC)*f 0+(1-equalFrontierC/(2+equalFrontierC))*f (1+equalFrontierC/2))))
    (limZ : ∀ f : ℝ → ℝ, (∀ s t, |f s-f t|≤|s-t|) → (∀ s, |f s|≤1) →
      Tendsto (fun i => ∫ ω,f (Z i ω) ∂Q) atTop
      (𝓝 (equalFrontierC*f 0+(1-equalFrontierC)*f upperShoulder))) :
    Tendsto (fun i => intTailProb Q (Z i) (integralStage P (Y i) 1)) atTop (𝓝 0) := by
  let r := 1+3*(equalFrontierC/(2+equalFrontierC))/4
  have C0 : 0<equalFrontierC := by linarith [equalFrontier_c_range.1]
  have d0 : 0<equalFrontierC/(2+equalFrontierC) := div_pos C0 (by linarith)
  have hr : upperShoulder<r := by unfold upperShoulder r; linarith
  have lr : r<1+equalFrontierC/(2+equalFrontierC) := by unfold r; linarith
  have H := high_bulk_fixed_tail_prob Q Z hz iz limZ hr
  have E := (tendsto_order.1 (middle_continuation_limit P Y limY)).1 r lr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · exact Eventually.of_forall (fun i => integral_nonneg (fun ω => by split_ifs <;> norm_num))
  · filter_upwards [E] with i hi
    exact intTailProb_antitone Q (hz i) hi.le

#print axioms high_bulk_moving_tail_prob
#print axioms high_bulk_fixed_tail_prob
#print axioms high_bulk_truncated_mean
#print axioms high_bulk_fixed_tail_escape
end
end OrderValue
