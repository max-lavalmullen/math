import MathProofs.WassersteinGaussianTiltedBounds
import MathProofs.WassersteinGaussianEntropySourceEndpoint

/-! The actual source entropy mixed term is integrable through f=0.
The cutoff identity cancels the apparent 1/τ singularity, leaving
3 ε |∂f|² per target coordinate. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

set_option maxHeartbeats 2000000 in
theorem gaussianSourceEntropyFlux_squaredWeight_integrable {d q : ℕ} {Ω : Set (Coord d)}
    (hΩ : IsOpen Ω) {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
    [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {D : Set (Coord q)} (hD : MeasurableSet D)
    (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    {R : ℝ} (hR : 0 ≤ R) (hDsq : ∀ y ∈ D, heatNormSq y ≤ R)
    {f : Coord d → ℝ} (hf : ContDiff ℝ ∞ f) (hC : HasCompactSupport f)
    (hFΩ : tsupport f ⊆ Ω) (hF : ∀ x, 0 ≤ f x)
    {ε : ℝ} (hε : 0 < ε) (i : Fin d) (mv : Measurable (v i)) :
    let τ (x : Coord d) := ε*(f x)^2
    Integrable (fun x ↦ sourceDirectional (Pi.single i 1) τ x *
      gaussianSourceEntropyFlux τ κ v i x) volume := by
  intro τ
  let e : Coord d := Pi.single i 1
  let a := sourceDirectional e τ
  let U := Ω ∩ {x | 0 < f x}
  let B := gaussianSourceEntropyFlux τ κ v i
  let B' (x : Coord d) := ∫ z, (1+Real.log (gaussianSourceDensity τ κ x z))*
    gaussianSourceDensityDeriv τ κ v i x z
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.mul (hf.pow 2)
  have ma : Measurable a := (sourceDirectional_smooth e hτ).continuous.measurable
  have mU : MeasurableSet U := hΩ.measurableSet.inter (isOpen_lt continuous_const hf.continuous).measurableSet
  obtain ⟨M,N⟩ := gaussianSourceDensity_and_deriv_measurable κ τ hτ v i mv
  have MZ := ((measurable_const : Measurable (fun _ : Coord d × Coord q ↦ (1:ℝ))).add M.log).mul N
  have mB' : Measurable B' := MZ.stronglyMeasurable.integral_prod_right'.measurable
  have old2 (j : Fin q) : Integrable (fun p ↦ (v i p j)^2) (phaseMeasure Ω κ) := by
    have H := admissible_coordinate_memLp hv i j
    exact (memLp_two_iff_integrable_sq H.aestronglyMeasurable).mp H
  have oldI (j : Fin q) : Integrable (Ω.indicator (fun x ↦ ∫ y, (v i (x,y) j)^2 ∂κ x)) volume := by
    apply (integrable_indicator_iff hΩ.measurableSet).mpr
    exact integral_fiber_integrable (Ω:=Ω) (κ:=κ) (old2 j)
  have allI : ∀ᵐ x ∂volume.restrict Ω, ∀ j, Integrable (fun y ↦ (v i (x,y) j)^2) (κ x) :=
    ae_all_iff.mpr fun j ↦ ((Measure.integrable_compProd_iff (old2 j).aestronglyMeasurable).mp (old2 j)).1
  have AA : ∀ᵐ x ∂volume, x ∈ Ω → κ x Dᶜ = 0 ∧
      ∀ j, Integrable (fun y ↦ (v i (x,y) j)^2) (κ x) :=
    (ae_restrict_iff' hΩ.measurableSet).mp (hκ.and allI)
  have mV (x : Coord d) (j : Fin q) : Measurable (fun y ↦ v i (x,y) j) :=
    (measurable_pi_apply j).comp (mv.comp (measurable_const.prodMk measurable_id))
  have hV (x : Coord d) (j : Fin q) (H : Integrable (fun y ↦ (v i (x,y) j)^2) (κ x)) :
      MemLp (fun y ↦ v i (x,y) j) 2 (κ x) :=
    (memLp_two_iff_integrable_sq (mV x j).aestronglyMeasurable).mpr H
  have fΩ (x : Coord d) (hx : x ∉ Ω) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hFΩ h))
  have Eq : B =ᵐ[volume] U.indicator B' := by
    filter_upwards [AA] with x hx
    by_cases h : x ∈ U
    · have ht : 0 < τ x := by dsimp [τ]; exact mul_pos hε (sq_pos_of_ne_zero (show 0 < f x from h.2).ne')
      have hu : ∀ᵐ y ∂κ x, heatNormSq y ≤ R := (ae_iff.mpr (hx h.1).1).mono hDsq
      have H := gaussianEntropy_source_coefficient_eq_flux_score_compact i x ht (mV x)
        (fun j ↦ (hV x j ((hx h.1).2 j)).integrable (by norm_num)) hR hu
      simpa only [B,B',indicator_of_mem h,gaussianSourceEntropyFlux,dif_pos ht] using H.symm
    · have ff : f x = 0 := by
        by_contra J
        exact h ⟨hFΩ (subset_closure J),lt_of_le_of_ne (hF x) (Ne.symm J)⟩
      have ht : ¬0 < τ x := by simp [τ,ff]
      simp [B,gaussianSourceEntropyFlux,ht,h]
  have mB : AEStronglyMeasurable B volume := (mB'.indicator mU).aestronglyMeasurable.congr Eq.symm
  let b := sourceDirectional e f
  have bS : ContDiff ℝ ∞ b := sourceDirectional_smooth e hf
  have bC : HasCompactSupport b := hC.fderiv_apply ℝ e
  have iB : Integrable (fun x ↦ 3*ε*(b x)^2) volume := by
    have S : Continuous (fun x ↦ 3*ε*(b x)^2) := continuous_const.mul (bS.continuous.pow 2)
    have C : HasCompactSupport (fun x ↦ 3*ε*(b x)^2) := bC.mono (fun x hx h ↦ hx (by simp [h]))
    exact S.integrable_of_hasCompactSupport C
  have iG : Integrable (fun x ↦ ∑ j : Fin q,
      (Ω.indicator (fun x ↦ ∫ y, (v i (x,y) j)^2 ∂κ x) x+3*ε*(b x)^2)) volume :=
    integrable_finset_sum Finset.univ fun j _ ↦ (oldI j).add iB
  refine iG.mono' (ma.aestronglyMeasurable.mul mB) ?_
  filter_upwards [AA] with x hx
  by_cases h : 0 < f x
  · have hΩx : x ∈ Ω := hFΩ (subset_closure h.ne')
    have ht : 0 < τ x := by dsimp [τ]; exact mul_pos hε (sq_pos_of_ne_zero h.ne')
    have hu : ∀ᵐ y ∂κ x, heatNormSq y ≤ R := (ae_iff.mpr (hx hΩx).1).mono hDsq
    let s := Real.toNNReal (τ x)
    let hs : s ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
    let J (j : Fin q) (z : Coord q) := gaussianEffectiveFlux hs (κ x) (fun y ↦ v i (x,y)) (a x) z j
    have iy (j : Fin q) : MemLp (fun y : Coord q ↦ y j) 2 (κ x) := by
      apply MemLp.of_bound (measurable_pi_apply j).aestronglyMeasurable (Real.sqrt R)
      filter_upwards [hu] with y hy
      have hh : (y j)^2 ≤ R := (Finset.single_le_sum (fun k _ ↦ sq_nonneg (y k))
        (Finset.mem_univ j)).trans hy
      simpa only [Real.norm_eq_abs,Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hh
    have BA : a x = 2*ε*f x*b x := congrFun (squared_cutoff_directional e ε hf) x
    have sq : (3/2:ℝ)*(a x)^2*((2*(s:ℝ))⁻¹) = 3*ε*(b x)^2 := by
      rw [BA,show (s:ℝ) = ε*(f x)^2 from Real.coe_toNNReal _ ht.le]
      field_simp [hε.ne',h.ne']
      ring
    have EJ : B x = ∑ j, ∫ z, gaussianObservedScore hs (κ x) j z*J j z := by
      simp only [B,gaussianSourceEntropyFlux,dif_pos ht,a,e,J] <;> rfl
    change |a x*B x| ≤ ∑ j : Fin q, (Ω.indicator
      (fun x ↦ ∫ y, (v i (x,y) j)^2 ∂κ x) x+3*ε*(b x)^2)
    rw [EJ,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have Z := gaussian_entropy_mixed_abs_le hs (κ x) j (mV x j)
      (hV x j ((hx hΩx).2 j)) (iy j) (a x)
    rw [sq] at Z
    simpa only [indicator_of_mem hΩx,J] using Z
  · have ff : f x = 0 := le_antisymm (not_lt.mp h) (hF x)
    have zero : B x = 0 := by simp [B,gaussianSourceEntropyFlux,τ,ff]
    change |a x*B x| ≤ _
    rw [zero,mul_zero,abs_zero]
    have old0 (j : Fin q) : 0 ≤ Ω.indicator (fun x ↦ ∫ y, (v i (x,y) j)^2 ∂κ x) x := by
      exact indicator_nonneg (fun y _ ↦ integral_nonneg fun z ↦ sq_nonneg (v i (y,z) j)) x
    exact Finset.sum_nonneg fun j _ ↦ add_nonneg (old0 j) (by positivity)

#print axioms gaussianSourceEntropyFlux_squaredWeight_integrable
end
end WassersteinHarmonicMapUniqueness
