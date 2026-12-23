import MathProofs.SequentialGapEntropyTenW33

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 3500000

def entropyWeightDensity (b w z : ℝ) : ℝ :=
  let L := gapLikelihood b 1 z
  phi z*(L-1)^2/gapMix w L

theorem entropyWeight_density_continuous {b l r : ℝ} (hl : 0 < l) (hR : r < 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ entropyWeightDensity b p.1 p.2)
      (Icc l r ×ˢ (univ : Set ℝ)) := by
  let L := fun p : ℝ × ℝ ↦ gapLikelihood b 1 p.2
  have hcL : Continuous L := by unfold L gapLikelihood; fun_prop
  have hp : Continuous phi := continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_phi z).continuousAt
  have hM : Continuous (fun p : ℝ × ℝ ↦ gapMix p.1 (L p)) := by unfold gapMix; fun_prop
  have hx (p : ℝ × ℝ) (hp : p ∈ Icc l r ×ˢ (univ : Set ℝ)) :
      gapMix p.1 (L p) ≠ 0 :=
    (gapMix_pos ⟨hl.trans_le hp.1.1,hp.1.2.trans_lt hR⟩ (gapLikelihood_pos b 1 p.2)).ne'
  exact ((hp.comp continuous_snd).mul ((hcL.sub continuous_const).pow 2)).continuousOn.div hM.continuousOn hx

theorem gapEntropy_weight_hasDerivAt {b w z : ℝ} (hw : w ∈ Ioo 0 1) :
    HasDerivAt (fun x ↦ -(gapEntropyDensity b x 1 z)) (entropyWeightDensity b w z) w := by
  let L := gapLikelihood b 1 z
  let M := gapMix w L
  have hm : M ≠ 0 := (gapMix_pos hw (gapLikelihood_pos b 1 z)).ne'
  have hM : HasDerivAt (fun x ↦ gapMix x L) (L-1) w := by
    have h := ((hasDerivAt_const w (1:ℝ)).sub (hasDerivAt_id w)).add
      ((hasDerivAt_id w).mul_const L)
    convert h using 1
    ring
  have hh := (((Real.hasDerivAt_log hm).comp w hM).const_mul (1-L)).const_add (L*Real.log L)
  convert (hh.const_mul (phi z)).neg using 1
  change phi z*(L-1)^2/M = -(phi z*((1-L)*(M⁻¹*(L-1))))
  field_simp [hm]
  ring

private theorem compactWeightSecant_ftc {P F : ℝ → ℝ → ℝ} {l r K Z : ℝ}
    (hlr : l ≤ r) (hZ : 0 ≤ Z)
    (hc : ContinuousOn (Function.uncurry F) (Icc l r ×ˢ (univ : Set ℝ)))
    (hD : ∀ w ∈ Icc l r, ∀ z, HasDerivAt (fun t ↦ -P t z) (F w z) w)
    (hP : ∀ w ∈ Icc l r, Continuous (P w))
    (hK : ∀ w ∈ Icc l r, K ≤ ∫ z in (0:ℝ)..Z, F w z) :
    K*(r-l) ≤ (∫ z in (0:ℝ)..Z, P l z) - (∫ z in (0:ℝ)..Z, P r z) := by
  have hF (z : ℝ) : (∫ w in l..r, F w z) = P l z-P r z := by
    have hc' : ContinuousOn (fun w ↦ F w z) (Icc l r) :=
      hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun w hw ↦ ⟨hw,mem_univ _⟩)
    have hi := hc'.intervalIntegrable_of_Icc (μ := volume) hlr
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun w hw ↦ hD w (by rwa [uIcc_of_le hlr] at hw) z) hi]
    ring
  have hcK : ContinuousOn (Function.uncurry F) (Icc l r ×ˢ Icc (0:ℝ) Z) :=
    hc.mono (prod_mono Subset.rfl (subset_univ _))
  have hi : IntegrableOn (Function.uncurry F) (Ioc l r ×ˢ Ioc (0:ℝ) Z) :=
    (hcK.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hi' : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc l r)).prod (volume.restrict (Ioc (0:ℝ) Z))) := by
    rwa [Measure.prod_restrict]
  have hSwap : (∫ w in l..r, ∫ z in (0:ℝ)..Z, F w z) =
      ∫ z in (0:ℝ)..Z, ∫ w in l..r, F w z := by
    simp_rw [intervalIntegral.integral_of_le hlr,intervalIntegral.integral_of_le hZ]
    exact integral_integral_swap hi'
  have hiMain : IntervalIntegrable (fun w ↦ ∫ z in (0:ℝ)..Z, F w z) volume l r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlr]
    simp only [intervalIntegral.integral_of_le hZ]
    exact hi'.integral_prod_left
  have hLower := intervalIntegral.integral_mono_on hlr
    (intervalIntegrable_const (c:=K)) hiMain hK
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hLower
  rw [hSwap] at hLower
  simp_rw [hF] at hLower
  rw [intervalIntegral.integral_sub
    ((hP l ⟨le_rfl,hlr⟩).intervalIntegrable 0 Z)
    ((hP r ⟨hlr,le_rfl⟩).intervalIntegrable 0 Z)] at hLower
  simpa [mul_comm] using hLower

theorem entropyWeight_integrated_secant {b l r K : ℝ}
    (hl : 0 < l) (hlr : l ≤ r) (hr : r < 1)
    (hK : ∀ w ∈ Icc l r, K ≤ ∫ z in (0:ℝ)..10, entropyWeightDensity b w z) :
    K*(r-l) ≤ (∫ z in (0:ℝ)..10, gapEntropyDensity b l 1 z) -
      (∫ z in (0:ℝ)..10, gapEntropyDensity b r 1 z) := by
  have gcont (w : ℝ) (hw : w ∈ Ioo 0 1) : Continuous (gapEntropyDensity b w 1) := by
    have hL : Continuous (gapLikelihood b 1) := by unfold gapLikelihood; fun_prop
    have hp : Continuous phi := continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_phi z).continuousAt
    have he : ContinuousOn (gapEntropy w) (Ioi 0) := fun x hx ↦
      (gapEntropy_hasDerivAt hw hx).continuousAt.continuousWithinAt
    exact hp.mul (he.comp_continuous hL (fun z ↦ gapLikelihood_pos b 1 z))
  refine compactWeightSecant_ftc (P:=fun w z ↦ gapEntropyDensity b w 1 z)
    (F:=entropyWeightDensity b) hlr (by norm_num) (entropyWeight_density_continuous hl hr)
    (fun w hw z ↦ gapEntropy_weight_hasDerivAt ⟨hl.trans_le hw.1, hw.2.trans_lt hr⟩)
    (fun w hw ↦ gcont w ⟨hl.trans_le hw.1,hw.2.trans_lt hr⟩) hK

theorem gap_secant_of_entropy_integral {b l r K : ℝ}
    (hb : b ∈ Icc 0 (9/4)) (hl : 10/21 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1/2)
    (hK : ∀ w ∈ Icc l r, K ≤ ∫ z in (0:ℝ)..10, entropyWeightDensity b w z) :
    K*(r-l)-(16:ℝ)/10^9 ≤
      b^2*((J b b l-J 0 b l)-(J b b r-J 0 b r)) := by
  have hl0 : 0 < l := (by norm_num : (0:ℝ) < 10/21).trans_le hl
  have hr1 : r < 1 := hr.trans_lt (by norm_num)
  have hL := abs_le.mp (gapEntropy_at_ten_error hb ⟨hl0,hlr.trans_lt hr1⟩ hl (hlr.trans hr))
  have hR := abs_le.mp (gapEntropy_at_ten_error hb ⟨hl0.trans_le hlr,hr1⟩ (hl.trans hlr) hr)
  have H := entropyWeight_integrated_secant hl0 hlr hr1 hK
  linarith only [H,hL.1,hR.2]

#print axioms entropyWeight_integrated_secant
#print axioms gap_secant_of_entropy_integral
end
end MathProofs.SequentialRobustLearning
