import MathProofs.WassersteinGaussianLabelDyadicMass
import MathProofs.WassersteinGaussianLabelSourceLimit

/-! The time-averaged weak test tends to the positive-time endpoint;
no differentiability of the endpoint is needed. -/
open MeasureTheory Set Filter
open scoped Topology Interval
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem dyadicHeatTime_succ_eq_half (n : ℕ) :
    dyadicHeatTime (n+1) = dyadicHeatTime n/2 := by
  simp only [dyadicHeatTime,one_div,pow_succ]
  ring

theorem dyadicHeatTime_slab_length_pos (n : ℕ) :
    0 < dyadicHeatTime n-dyadicHeatTime (n+1) := by
  rw [dyadicHeatTime_succ_eq_half]
  linarith [dyadicHeatTime_pos n]

theorem dyadicHeatTime_slab_average_tendsto {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 L))
    (hi : ∀ n, IntervalIntegrable f volume (dyadicHeatTime (n+1)) (dyadicHeatTime n)) :
    Tendsto (fun n : ℕ ↦ (∫ t in dyadicHeatTime (n+1)..dyadicHeatTime n, f t) /
      (dyadicHeatTime n-dyadicHeatTime (n+1))) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have H := (Metric.tendsto_nhds.mp hf) (ε/2) (half_pos hε)
  obtain ⟨δ,hδ,hW⟩ := Metric.mem_nhdsWithin_iff.mp H
  have T := dyadicHeatTime_tendsto_zero.mono_right nhdsWithin_le_nhds
  have ev := T.eventually (Iio_mem_nhds hδ)
  filter_upwards [ev] with n hn
  let a := dyadicHeatTime (n+1)
  let b := dyadicHeatTime n
  have hab : a ≤ b := dyadicHeatTime_succ_le n
  have hl : 0 < b-a := dyadicHeatTime_slab_length_pos n
  have hh (t : ℝ) (ht : t∈Icc a b) : ‖f t-L‖ ≤ ε/2 := by
    have ht₀ : 0 < t := (dyadicHeatTime_pos (n+1)).trans_le ht.1
    have htδ : t < δ := ht.2.trans_lt hn
    have htB : dist t 0 < δ := by simpa [Real.dist_eq,abs_of_nonneg ht₀.le] using htδ
    have W : dist (f t) L < ε/2 := hW ⟨Metric.mem_ball.mpr htB,ht₀⟩
    simpa only [Real.dist_eq, Real.norm_eq_abs] using W.le
  have iG : IntervalIntegrable (fun t ↦ f t-L) volume a b :=
    (hi n).sub intervalIntegrable_const
  have V : ‖∫ t in a..b, f t-L‖ ≤ ε/2 *(b-a) := by
    calc
      _ ≤ ∫ t in a..b, ‖f t-L‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ _t in a..b, ε/2 := intervalIntegral.integral_mono_on hab iG.norm intervalIntegrable_const hh
      _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  change dist ((∫ t in a..b, f t)/(b-a)) L < ε
  have iF : IntervalIntegrable f volume a b := hi n
  have eq : (∫ t in a..b, f t)/(b-a) - L = (∫ t in a..b, f t-L)/(b-a) := by
    rw [intervalIntegral.integral_sub iF intervalIntegrable_const,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp [hl.ne']
  rw [Real.dist_eq,eq,abs_div,abs_of_nonneg hl.le]
  apply (div_lt_iff₀ hl).2
  rw [Real.norm_eq_abs] at V
  exact V.trans_lt (mul_lt_mul_of_pos_right (by linarith) hl)


/-- The logarithmic kinetic estimate costs at most a factor linear in the
dyadic index after normalizing a time slab, even at arbitrarily small time. -/
theorem dyadicHeatTime_log_bound (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (dyadicHeatTime (n+1)) (dyadicHeatTime n)) :
    t*(1+|Real.log t|) ≤ 4*(dyadicHeatTime n-dyadicHeatTime (n+1))*((n:ℝ)+1) := by
  have hb : dyadicHeatTime n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have tp : 0 < t := (dyadicHeatTime_pos (n+1)).trans_le ht.1
  have t1 : t ≤ 1 := ht.2.trans hb
  have al := Real.log_le_log (dyadicHeatTime_pos (n+1)) ht.1
  have Al : Real.log (dyadicHeatTime (n+1)) = -((n:ℝ)+1)*Real.log 2 := by
    unfold dyadicHeatTime
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one, Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  rw [Al] at al
  have L2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have nn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have C : 1+|Real.log t| ≤ 2*((n:ℝ)+1) := by
    rw [abs_of_nonpos (Real.log_nonpos tp.le t1)]
    linarith only [al, mul_le_mul_of_nonneg_left L2 (by positivity : 0 ≤ (n:ℝ)+1),nn]
  calc
    _ ≤ dyadicHeatTime n*(2*((n:ℝ)+1)) :=
      mul_le_mul ht.2 C (by linarith [abs_nonneg (Real.log t)]) (dyadicHeatTime_pos n).le
    _ = _ := by rw [dyadicHeatTime_succ_eq_half]; ring

theorem limit_zero_of_dyadic_integrated_test
    {d a : ℕ → ℝ} {A C : ℝ} (hd : Summable d) (hD : ∀ n, 0 ≤ d n)
    (hC : 0 ≤ C)
    (hlim : Tendsto (fun n ↦ a n/(dyadicHeatTime n-dyadicHeatTime (n+1))) atTop (𝓝 A))
    (hbound : ∀ n, (a n)^2 ≤
      C^2*(dyadicHeatTime n-dyadicHeatTime (n+1))^2*(((n:ℝ)+1)*d n)) :
    A = 0 := by
  apply limit_zero_of_dyadic_control hd hD (show 0 < C+1 by linarith) hlim
  intro n
  let l := dyadicHeatTime n-dyadicHeatTime (n+1)
  let w := ((n:ℝ)+1)*d n
  have hl : 0 < l := dyadicHeatTime_slab_length_pos n
  have hw : 0 ≤ w := mul_nonneg (by positivity) (hD n)
  change |a n/l| ≤ (C+1)*Real.sqrt w
  have B : (a n/l)^2 ≤ C^2*w := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hl)).2
    convert hbound n using 1 <;> ring
  have J : |a n/l| ≤ C*Real.sqrt w := by
    rw [← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C)]
    apply Real.le_sqrt_of_sq_le
    rwa [sq_abs]
  exact J.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

#print axioms dyadicHeatTime_slab_average_tendsto
#print axioms dyadicHeatTime_log_bound
#print axioms limit_zero_of_dyadic_integrated_test
end
end WassersteinHarmonicMapUniqueness
