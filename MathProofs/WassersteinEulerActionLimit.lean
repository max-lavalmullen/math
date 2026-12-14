import MathProofs.WassersteinEulerReferenceAction
import MathProofs.WassersteinEulerRiemannAction

/-! Uniform tests for the energy at the left nodes compare the genuine
particle action with the exact law's Riemann sums. -/
open MeasureTheory MeasureTheory.Measure Set Filter Function
open scoped ENNReal ContDiff Topology Interval
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1800000
variable {q : ℕ}
local notation "Y" => Coord q
local notation "P" => (ℝ×Y)

theorem smooth_density_equal_euler_action_tendsto {r : P → ℝ} (rc : Continuous r)
    (r0 : ∀ x, 0 ≤ r x) {V : P → Y} (Vs : ContDiff ℝ 2 V)
    {S : Set Y} (cS : IsCompact S) (sup : tsupport V ⊆ univ ×ˢ S)
    {a b : ℝ} (ab : a ≤ b) :
    let μ (u : ℝ) : Measure Y := volume.withDensity (fun z ↦ ENNReal.ofReal (r (u,z)))
    let F (p : P) := ‖dualEuclidean q (V p)‖^2
    (∀ u ∈ Icc a b, IsProbabilityMeasure (μ u)) →
    (∀ g : Y → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∀ u ∈ Icc a b,
      HasDerivAt (fun w ↦ ∫ z, g z*r (w,z) ∂volume)
        (∫ z, r (u,z)*fderiv ℝ g z (V (u,z)) ∂volume) u) →
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n+1), ((b-a)/((n:ℝ)+1)) *
      (∫ z, F (equalEulerGrid a b n i,eulerMeshPoint V (equalEulerGrid a b n) z i) ∂μ a))
      atTop (𝓝 (∫ t in a..b, ∫ z, F (t,z) ∂μ t)) := by
  intro μ F pμ weak
  obtain ⟨D,D0,Vs',Vc',bd,lipV,lipT⟩ := compact_drift_slice_jets (a:=a) (b:=b) cS Vs sup
  obtain ⟨Fs,F0,M,M0,fs,fc,fA,fB⟩ :=
    euclidean_kinetic_observable_regularity (a:=a) (b:=b) Vs cS sup
  let T := b-a
  have T0 : 0 ≤ T := sub_nonneg.mpr ab
  let C := (M*Real.exp (D*T))*D+(Real.exp (2*D*T)*(M+M*D*T))*D^2+
    (M*Real.exp (D*T))*D*D/2
  have C0 : 0 ≤ C := by unfold C; positivity
  let t (n : ℕ) := equalEulerGrid a b n
  let h (n : ℕ) := (b-a)/((n:ℝ)+1)
  have hn (n : ℕ) : 0 < (n:ℝ)+1 := by positivity
  have h0 (n : ℕ) : 0 ≤ h n := div_nonneg T0 (hn n).le
  have st (n i : ℕ) : t n (i+1)-t n i = h n := equal_euler_grid_step a b n i
  have mid (n i : ℕ) (hi : i ≤ n+1) : t n i ∈ Icc a b := by
    change a+(i:ℝ)*h n ∈ _
    have hi' : (i:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hi
    have U : (i:ℝ)*h n ≤ b-a := by
      simpa only [h, mul_div_cancel₀ _ (hn n).ne'] using mul_le_mul_of_nonneg_right hi' (h0 n)
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (h0 n)),by linarith⟩
  let G (t : ℝ) := ∫ z, F (t,z) ∂μ t
  let Gp (n i : ℕ) := ∫ z, F (t n i,eulerMeshPoint V (t n) z i) ∂μ a
  have compare (n i : ℕ) (hi : i < n+1) : |Gp n i-G (t n i)| ≤ C*h n*T := by
    have m := mid n i (Nat.le_of_lt hi)
    obtain ⟨L,eL,_,W⟩ := smooth_density_euler_weak_error_uniform_test_jets rc r0 Vs ab D0 M0 M0
      Vs' Vc' bd lipV lipT (fs (t n i)) (fc (t n i)) (fA _ m) (fB _ m) pμ weak
    have w := W i (t n) (h n) (equal_euler_grid_start a b n) m.2
      (fun j _ ↦ sub_nonneg.mp ((st n j) ▸ h0 n)) (fun j _ ↦ (st n j).le)
    change |G (t n i)-Gp n i| ≤ L*h n*(t n i-a) at w
    rw [abs_sub_comm] at w
    have eq : L = C := eL
    rw [eq] at w
    exact w.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right m.2 a) (mul_nonneg C0 (h0 n)))
  let Dn (n : ℕ) := ∑ i ∈ Finset.range (n+1), h n*Gp n i
  let Rn (n : ℕ) := ∑ i ∈ Finset.range (n+1), h n*G (t n i)
  have err (n : ℕ) : |Dn n-Rn n| ≤ (C*h n*T)*T := by
    unfold Dn Rn
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), |h n*Gp n i-h n*G (t n i)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _ ∈ Finset.range (n+1), (C*h n*T)*h n := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_sub,abs_mul,abs_of_nonneg (h0 n),mul_comm (h n)]
        exact mul_le_mul_of_nonneg_right (compare n i (Finset.mem_range.mp hi)) (h0 n)
      _ = (C*h n*T)*T := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
        have total : ((n:ℝ)+1)*h n = T := mul_div_cancel₀ _ (hn n).ne'
        rw [mul_left_comm,total,mul_comm]
  have Gh : ContinuousOn G (Icc a b) := smooth_density_compact_observable_continuous rc r0
    Fs.continuous cS F0
  have Rlim : Tendsto Rn atTop (𝓝 (∫ u in a..b, G u)) := euler_equal_mesh_action_tendsto ab Gh
  have hlim : Tendsto h atTop (𝓝 0) := by
    simpa [h,Function.comp_def,Nat.cast_add] using
      (tendsto_const_div_atTop_nhds_zero_nat (b-a)).comp (tendsto_add_atTop_nat 1)
  have zlim : Tendsto (fun n ↦ Dn n-Rn n) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have ul : Tendsto (fun n ↦ C*h n*T*T) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using ((hlim.const_mul C).mul_const T).mul_const T
    apply squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ul
    simpa only [Real.dist_eq,sub_zero] using err n
  have L := zlim.add Rlim
  simp only [sub_add_cancel,zero_add] at L
  exact L

#print axioms smooth_density_equal_euler_action_tendsto
end
end WassersteinHarmonicMapUniqueness
