import MathProofs.WassersteinSlabPairing
import MathProofs.WassersteinDyadicTestLimit

/-! Scalar dyadic control of the space-time label flux. The slab estimate
uses the genuine slab lengths and only a summable total dissipation. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology Interval
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem dyadic_interval_kinetic_bound {k : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (hi : IntervalIntegrable k volume (dyadicHeatTime (n+1)) (dyadicHeatTime n))
    (hk : ∀ t ∈ Icc (dyadicHeatTime (n+1)) (dyadicHeatTime n),
      k t ≤ C*(t*(1+|Real.log t|))) :
    (∫ t in dyadicHeatTime (n+1)..dyadicHeatTime n, k t) ≤
      4*C*(dyadicHeatTime n-dyadicHeatTime (n+1))^2*((n:ℝ)+1) := by
  let a := dyadicHeatTime (n+1)
  let b := dyadicHeatTime n
  have hab : a ≤ b := dyadicHeatTime_succ_le n
  calc
    _ ≤ ∫ _t in a..b, C*(4*(b-a)*((n:ℝ)+1)) :=
      intervalIntegral.integral_mono_on hab hi intervalIntegrable_const fun t ht ↦
        (hk t ht).trans (mul_le_mul_of_nonneg_left (dyadicHeatTime_log_bound n ht) hC)
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring

theorem dyadic_spaceTime_weak_test_zero {X : Type*} [MeasurableSpace X] {V : Measure X}
    [SFinite V] {D K g : X × ℝ → ℝ} {ψ : X → ℝ} {L B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (mψ : Measurable ψ) (hψ : ∀ x, |ψ x| ≤ B)
    (mG : Measurable g)
    (hD : ∀ n, Integrable D (V.prod (volume.restrict (Ioc (dyadicHeatTime (n+1)) (dyadicHeatTime n)))))
    (hK : ∀ n, Integrable K (V.prod (volume.restrict (Ioc (dyadicHeatTime (n+1)) (dyadicHeatTime n)))))
    (pos : ∀ n, ∀ᵐ p ∂(V.prod (volume.restrict (Ioc (dyadicHeatTime (n+1)) (dyadicHeatTime n)))),
      0 ≤ D p ∧ 0 ≤ K p ∧ (g p)^2 ≤ D p*K p)
    (kin : ∀ n, ∀ t ∈ Icc (dyadicHeatTime (n+1)) (dyadicHeatTime n),
      (∫ x,K (x,t) ∂V) ≤ C*(t*(1+|Real.log t|)))
    (sumD : Summable (fun n ↦ ∫ t in dyadicHeatTime (n+1)..dyadicHeatTime n, ∫ x,D (x,t) ∂V))
    (hlim : Tendsto (fun t ↦ ∫ x,g (x,t)*ψ x ∂V) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    L = 0 := by
  let d (n : ℕ) := ∫ t in dyadicHeatTime (n+1)..dyadicHeatTime n, ∫ x,D (x,t) ∂V
  let A (t : ℝ) := ∫ x,g (x,t)*ψ x ∂V
  let a (n : ℕ) := ∫ t in dyadicHeatTime (n+1)..dyadicHeatTime n, A t
  let W (n : ℕ) := (volume : Measure ℝ).restrict (Ioc (dyadicHeatTime (n+1)) (dyadicHeatTime n))
  let l (n : ℕ) := dyadicHeatTime n-dyadicHeatTime (n+1)
  have P (n : ℕ) := slab_test_pairing_sq hB (hD n) (hK n)
    ((pos n).mono fun _ h ↦ h.1) ((pos n).mono fun _ h ↦ h.2.1)
    mG.aestronglyMeasurable (mψ.comp measurable_fst).aestronglyMeasurable
    ((pos n).mono fun _ h ↦ h.2.2) (Eventually.of_forall fun p ↦ hψ p.1)
  have eqD (n : ℕ) : d n = ∫ p,D p ∂(V.prod (W n)) := by
    dsimp only [d]
    rw [intervalIntegral.integral_of_le (dyadicHeatTime_succ_le n)]
    exact (integral_prod_symm _ (hD n)).symm
  have eqA (n : ℕ) : a n = ∫ p,g p*ψ p.1 ∂(V.prod (W n)) := by
    dsimp only [a]
    rw [intervalIntegral.integral_of_le (dyadicHeatTime_succ_le n)]
    exact (integral_prod_symm _ (P n).1).symm
  have iA (n : ℕ) : IntervalIntegrable A volume (dyadicHeatTime (n+1)) (dyadicHeatTime n) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (dyadicHeatTime_succ_le n)]
    exact (P n).1.integral_prod_right
  have kB (n : ℕ) : (∫ p,K p ∂(V.prod (W n))) ≤ 4*C*(l n)^2*((n:ℝ)+1) := by
    rw [integral_prod_symm _ (hK n), ← intervalIntegral.integral_of_le (dyadicHeatTime_succ_le n)]
    apply dyadic_interval_kinetic_bound hC n _ (kin n)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (dyadicHeatTime_succ_le n)]
    exact (hK n).integral_prod_right
  have d0 (n : ℕ) : 0 ≤ d n := by
    rw [eqD]
    exact integral_nonneg_of_ae ((pos n).mono fun _ h ↦ h.1)
  apply limit_zero_of_dyadic_integrated_test (a:=a) (d:=d) sumD d0
    (show 0 ≤ 2*B*Real.sqrt C by positivity) (dyadicHeatTime_slab_average_tendsto hlim iA)
  intro n
  rw [eqA]
  have Q := (P n).2
  rw [← eqD n] at Q
  refine Q.trans ?_
  calc
    _ ≤ B^2*d n*(4*C*(l n)^2*((n:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (kB n) (mul_nonneg (sq_nonneg _) (d0 n))
    _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt hC]; unfold l; ring

#print axioms dyadic_interval_kinetic_bound
#print axioms dyadic_spaceTime_weak_test_zero
end
end WassersteinHarmonicMapUniqueness
