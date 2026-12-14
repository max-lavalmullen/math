import MathProofs.WassersteinSmoothDensityEulerStep
import MathProofs.WassersteinEulerPullbackTests

/-! Telescope the actual weak-consistency bounds using backward tests
and forward particles, for any real nonnegative finite time mesh. -/
open MeasureTheory Set Filter Function
open scoped ENNReal ContDiff Topology Interval
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1800000
variable {q : ℕ}
local notation "Y" => Coord q
local notation "P" => (ℝ×Y)

def eulerMeshPoint (V : P → Y) (t : ℕ → ℝ) (x : Y) : ℕ → Y
  | 0 => x
  | n+1 => let z := eulerMeshPoint V t x n
    z+(t (n+1)-t n) • V (t n,z)

theorem backward_test_eq_at_mesh_endpoint (V : P → Y) (t : ℕ → ℝ)
    (f : ℕ → Y → ℝ) {n : ℕ}
    (rel : ∀ i < n, ∀ z, f i z =
      f (i+1) (z+(t (i+1)-t i) • V (t i,z))) (x : Y) :
    f 0 x = f n (eulerMeshPoint V t x n) := by
  have h : ∀ i ≤ n, f 0 x = f i (eulerMeshPoint V t x i) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [ih (Nat.le_of_succ_le hi),rel i hi]
      rfl
  exact h n le_rfl

theorem smooth_density_euler_mesh_weak_error {r : P → ℝ} (rc : Continuous r)
    (r0 : ∀ x, 0 ≤ r x) {V : P → Y} (Vs : ContDiff ℝ 1 V)
    {n : ℕ} (t : ℕ → ℝ) (g : ℕ → Y → ℝ)
    {m M A B L T : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (L0 : 0 ≤ L) (T0 : 0 ≤ T)
    (mono : ∀ i < n, t i ≤ t (i+1)) (mesh : ∀ i < n, t (i+1)-t i ≤ m)
    (g2 : ∀ i ≤ n, ContDiff ℝ 2 (g i)) (gc : ∀ i ≤ n, HasCompactSupport (g i))
    (hA : ∀ i ≤ n, ∀ z, ‖fderiv ℝ (g i) z‖ ≤ A)
    (hB : ∀ i ≤ n, ∀ z, ‖fderiv ℝ (fderiv ℝ (g i)) z‖ ≤ B)
    (hV : ∀ u ∈ Icc (t 0) (t n), ∀ z, ‖V (u,z)‖ ≤ M)
    (dx : ∀ u ∈ Icc (t 0) (t n), ∀ z, ‖fderiv ℝ (fun z : Y ↦ V (u,z)) z‖ ≤ L)
    (dt : ∀ u ∈ Icc (t 0) (t n), ∀ w ∈ Icc (t 0) (t n), ∀ z,
      ‖V (u,z)-V (w,z)‖ ≤ T*|u-w|)
    (rel : ∀ i < n, ∀ z, g i z = g (i+1) (z+(t (i+1)-t i) • V (t i,z))) :
    let μ (u : ℝ) : Measure Y := volume.withDensity (fun z ↦ ENNReal.ofReal (r (u,z)))
    (∀ u ∈ Icc (t 0) (t n), IsProbabilityMeasure (μ u)) →
    (∀ f : Y → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → ∀ u ∈ Icc (t 0) (t n),
      HasDerivAt (fun w ↦ ∫ z, f z*r (w,z) ∂volume)
        (∫ z, r (u,z)*fderiv ℝ f z (V (u,z)) ∂volume) u) →
    |(∫ z, g n z ∂μ (t n))-(∫ z, g n (eulerMeshPoint V t z n) ∂μ (t 0))| ≤
      (A*T+B*M^2+A*L*M/2)*m*(t n-t 0) := by
  intro μ pμ weak
  let X (i : ℕ) := ∫ z, g i z ∂μ (t i)
  have mm {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) : t i ≤ t j := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih => exact (ih (Nat.le_of_succ_le jn)).trans (mono j jn)
  have mid (i : ℕ) (hi : i ≤ n) : t i ∈ Icc (t 0) (t n) :=
    ⟨mm (Nat.zero_le _) hi,mm hi le_rfl⟩
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hV _ (mid 0 (Nat.zero_le n)) 0)
  have R (i) (hi : i < n) :
      |X (i+1)-X i| ≤ (A*T+B*M^2+A*L*M/2)*(t (i+1)-t i)^2 := by
    let h := t (i+1)-t i
    have hh : 0 ≤ h := sub_nonneg.mpr (mono i hi)
    have eq : t i+h = t (i+1) := by unfold h; ring
    have sub : Icc (t i) (t i+h) ⊆ Icc (t 0) (t n) := by
      rw [eq]
      exact fun u hu ↦ ⟨(mid i (Nat.le_of_lt hi)).1.trans hu.1,hu.2.trans (mid (i+1) hi).2⟩
    have tV (u : ℝ) (hu : u ∈ Icc (t i) (t i+h)) (z : Y) :
        ‖V (u,z)-V (t i,z)‖ ≤ T*h := by
      apply (dt u (sub hu) (t i) (mid i (Nat.le_of_lt hi)) z).trans
      rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
      exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) T0
    have S := smooth_density_euler_step rc r0 Vs hh
      (fun u hu ↦ hV u (sub hu)) (dx _ (mid i (Nat.le_of_lt hi))) tV
      (g2 (i+1) hi) (gc (i+1) hi) A0 B0 (hA (i+1) hi) (hB (i+1) hi)
      (fun u hu ↦ pμ u (sub hu)) (fun f fs fc u hu ↦ weak f fs fc u (sub hu))
    change |(∫ z, g (i+1) z ∂μ (t i+h))-(∫ z, g (i+1) (z+h • V (t i,z)) ∂μ (t i))| ≤
      A*(T*h)*h+(B*M^2+A*L*M/2)*h^2 at S
    have E0 : (fun z ↦ g (i+1) (z+h • V (t i,z))) = g i :=
      funext fun z ↦ (rel i hi z).symm
    rw [eq,E0] at S
    change |(∫ z, g (i+1) z ∂μ (t (i+1)))-(∫ z, g i z ∂μ (t i))| ≤ _
    unfold h at S
    convert S using 1 <;> ring
  let C := A*T+B*M^2+A*L*M/2
  have nC : 0 ≤ C := by unfold C; positivity
  have Z := euler_telescope_mesh_defect n X (fun i ↦ t (i+1)-t i) (A:=0) (B:=C)
    nC (fun i hi ↦ sub_nonneg.mpr (mono i hi)) mesh
    (fun i hi ↦ by simpa only [zero_mul,zero_add,C] using R i hi)
  rw [Finset.sum_range_sub,zero_add] at Z
  have e0 : X 0 = ∫ z, g n (eulerMeshPoint V t z n) ∂μ (t 0) := by
    apply integral_congr_ae
    exact ae_of_all _ (backward_test_eq_at_mesh_endpoint V t g rel)
  rw [e0] at Z
  exact Z

#print axioms backward_test_eq_at_mesh_endpoint
#print axioms smooth_density_euler_mesh_weak_error
end
end WassersteinHarmonicMapUniqueness
