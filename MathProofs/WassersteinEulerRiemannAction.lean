import MathProofs.WassersteinEulerEqualMeshLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The exact reference action has convergent left-point Riemann sums
on the same equal mesh used by the Euler particles. -/
open MeasureTheory Set Filter Function
open scoped Topology Interval
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem euler_mesh_left_sum_error {a b : ℝ} (ab : a ≤ b) {f : ℝ → ℝ}
    (cf : ContinuousOn f (Icc a b)) {n : ℕ} (t : ℕ → ℝ)
    (za : t 0 = a) (zb : t n = b) (mono : ∀ i < n, t i ≤ t (i+1))
    {ω' : ℝ} (osc : ∀ i < n, ∀ u ∈ Icc (t i) (t (i+1)), |f u-f (t i)| ≤ ω') :
    |(∫ u in a..b, f u)-(∑ i ∈ Finset.range n, (t (i+1)-t i)*f (t i))| ≤ ω'*(b-a) := by
  have mm {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) : t i ≤ t j := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih => exact (ih (Nat.le_of_succ_le jn)).trans (mono j jn)
  have int (i : ℕ) (hi : i < n) : IntervalIntegrable f volume (t i) (t (i+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (mono i hi)]
    apply cf.mono
    intro u hu
    exact ⟨by rw [← za]; exact (mm (Nat.zero_le _) (Nat.le_of_lt hi)).trans hu.1,
      by rw [← zb]; exact hu.2.trans (mm hi le_rfl)⟩
  have J (i : ℕ) (hi : i < n) :
      |(∫ u in t i..t (i+1), f u)-(t (i+1)-t i)*f (t i)| ≤ ω'*(t (i+1)-t i) := by
    have E0 : (∫ u in t i..t (i+1), f u)-(t (i+1)-t i)*f (t i) =
        ∫ u in t i..t (i+1), f u-f (t i) := by
      rw [intervalIntegral.integral_sub (int i hi) intervalIntegrable_const,
        intervalIntegral.integral_const]
      rfl
    rw [E0,← Real.norm_eq_abs]
    have J0 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u ↦ f u-f (t i)) (a:=t i) (b:=t (i+1)) (C:=ω') (by
        intro u hu
        have hc := uIoc_subset_uIcc hu
        rw [uIcc_of_le (mono i hi)] at hc
        simpa only [Real.norm_eq_abs] using osc i hi u hc)
    simpa only [abs_of_nonneg (sub_nonneg.mpr (mono i hi)),mul_comm] using J0
  have S := intervalIntegral.sum_integral_adjacent_intervals (n:=n) int
  rw [← za,← zb,← S,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range n,
      |(∫ u in t i..t (i+1), f u)-(t (i+1)-t i)*f (t i)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ Finset.range n, ω'*(t (i+1)-t i) :=
      Finset.sum_le_sum fun i hi ↦ J i (Finset.mem_range.mp hi)
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_range_sub]

theorem euler_equal_mesh_action_tendsto {a b : ℝ} (ab : a ≤ b)
    {f : ℝ → ℝ} (cf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n+1), ((b-a)/((n:ℝ)+1))*f (equalEulerGrid a b n i))
      atTop (𝓝 (∫ u in a..b, f u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have uniform := isCompact_Icc.uniformContinuousOn_of_continuous cf
  let c := ε/(b-a+1)
  have c0 : 0 < c := div_pos hε (by linarith)
  obtain ⟨δ,δ0,H⟩ := Metric.uniformContinuousOn_iff.mp uniform c c0
  have dLim : Tendsto (fun n : ℕ ↦ (b-a)/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def,Nat.cast_add] using
      (tendsto_const_div_atTop_nhds_zero_nat (b-a)).comp (tendsto_add_atTop_nat 1)
  have ds : ∀ᶠ n : ℕ in atTop, (b-a)/((n:ℝ)+1) < δ :=
    dLim.eventually (gt_mem_nhds δ0)
  filter_upwards [ds] with n dn
  let t := equalEulerGrid a b n
  let h := (b-a)/((n:ℝ)+1)
  have hn : 0 < (n:ℝ)+1 := by positivity
  have h0 : 0 ≤ h := div_nonneg (sub_nonneg.mpr ab) hn.le
  have st (i : ℕ) : t (i+1)-t i = h := equal_euler_grid_step a b n i
  have m (i : ℕ) (_ : i < n+1) : t i ≤ t (i+1) := sub_nonneg.mp ((st i) ▸ h0)
  have inside (i : ℕ) (hi : i ≤ n+1) : t i ∈ Icc a b := by
    change a+(i:ℝ)*h ∈ _
    have hi' : (i:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hi
    have U : (i:ℝ)*h ≤ b-a := by
      simpa only [h, mul_div_cancel₀ _ hn.ne'] using mul_le_mul_of_nonneg_right hi' h0
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h0),by linarith⟩
  have osc (i : ℕ) (hi : i < n+1) (u : ℝ) (hu : u ∈ Icc (t i) (t (i+1))) :
      |f u-f (t i)| ≤ c := by
    have ui : u ∈ Icc a b :=
      ⟨(inside i (Nat.le_of_lt hi)).1.trans hu.1,hu.2.trans (inside (i+1) hi).2⟩
    have du : dist u (t i) < δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
      exact (sub_le_sub_right hu.2 _).trans_lt ((st i).trans_lt dn)
    exact le_of_lt (by simpa only [Real.dist_eq] using H u ui (t i) (inside i (Nat.le_of_lt hi)) du)
  have J := euler_mesh_left_sum_error ab cf t (equal_euler_grid_start a b n)
    (equal_euler_grid_end a b n) m osc
  simp_rw [st] at J
  rw [Real.dist_eq,abs_sub_comm]
  apply J.trans_lt
  have den : 0 < b-a+1 := by linarith
  have C : c*(b-a) < ε := by
    dsimp [c]
    rw [div_mul_eq_mul_div,div_lt_iff₀ den]
    nlinarith only [hε]
  exact C

#print axioms euler_mesh_left_sum_error
#print axioms euler_equal_mesh_action_tendsto
end
end WassersteinHarmonicMapUniqueness
