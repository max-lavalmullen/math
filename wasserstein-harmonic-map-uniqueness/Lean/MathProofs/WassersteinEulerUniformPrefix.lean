import MathProofs.WassersteinEulerWeakConvergence

/-! For a smooth compactly supported drift, smooth test expectations of
the genuine Euler particles converge at a uniform mesh-size rate. -/
open MeasureTheory Set Filter Function
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2000000
variable {q : ℕ}
local notation "Y" => Coord q
local notation "P" => (ℝ×Y)

theorem smooth_density_euler_weak_error_uniform_test_jets
    {r : P → ℝ} (rc : Continuous r) (r0 : ∀ x, 0 ≤ r x)
    {V : P → Y} (Vs : ContDiff ℝ 2 V) {a b D A B : ℝ} (ab : a ≤ b)
    (D0 : 0 ≤ D) (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (Vs' : ∀ t, ContDiff ℝ 2 (fun z : Y ↦ V (t,z)))
    (Vc' : ∀ t, HasCompactSupport (fun z : Y ↦ V (t,z)))
    (bd : ∀ t ∈ Icc a b, ∀ z, ‖V (t,z)‖ ≤ D ∧
      ‖fderiv ℝ (fun z : Y ↦ V (t,z)) z‖ ≤ D)
    (lipV : ∀ t ∈ Icc a b, ∀ y z : Y,
      ‖fderiv ℝ (fun z : Y ↦ V (t,z)) y-fderiv ℝ (fun z : Y ↦ V (t,z)) z‖ ≤ D*‖y-z‖)
    (lipT : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, ∀ z, ‖V (t,z)-V (u,z)‖ ≤ D*|t-u|)
    {f : Y → ℝ} (fs : ContDiff ℝ 2 f) (fc : HasCompactSupport f)
    (Ad : ∀ z, ‖fderiv ℝ f z‖ ≤ A) (B' : ∀ y z, ‖fderiv ℝ f z-fderiv ℝ f y‖ ≤ B*‖z-y‖) :
    let μ (u : ℝ) : Measure Y := volume.withDensity (fun z ↦ ENNReal.ofReal (r (u,z)))
    (∀ u ∈ Icc a b, IsProbabilityMeasure (μ u)) →
    (∀ g : Y → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∀ u ∈ Icc a b,
      HasDerivAt (fun w ↦ ∫ z, g z*r (w,z) ∂volume)
        (∫ z, r (u,z)*fderiv ℝ g z (V (u,z)) ∂volume) u) →
    ∃ C : ℝ, C = (A*Real.exp (D*(b-a)))*D+
      (Real.exp (2*D*(b-a))*(B+A*D*(b-a)))*D^2+(A*Real.exp (D*(b-a)))*D*D/2 ∧ 0 ≤ C ∧
    ∀ n (t : ℕ → ℝ) (m : ℝ), t 0 = a → t n ≤ b →
      (∀ i < n, t i ≤ t (i+1)) → (∀ i < n, t (i+1)-t i ≤ m) →
      |(∫ z, f z ∂μ (t n))-(∫ z, f (eulerMeshPoint V t z n) ∂μ a)| ≤ C*m*(t n-a) := by
  intro μ pμ w
  let T := b-a
  let A' := A*Real.exp (D*T)
  let B'₀ := Real.exp (2*D*T)*(B+A*D*T)
  have T0 : 0 ≤ T := sub_nonneg.mpr ab
  have A'0 : 0 ≤ A' := by unfold A'; positivity
  have B'0 : 0 ≤ B'₀ := by unfold B'₀; positivity
  refine ⟨A'*D+B'₀*D^2+A'*D*D/2,rfl,by positivity,?_⟩
  intro n t m e₁ e₂ mono mesh
  let h (i : ℕ) := t (i+1)-t i
  let U (i : ℕ) (z : Y) := V (t i,z)
  let g := backwardEulerTest U h n f
  have mm {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) : t i ≤ t j := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih => exact (ih (Nat.le_of_succ_le jn)).trans (mono j jn)
  have mid (i : ℕ) (hi : i ≤ n) : t i ∈ Icc a b := by
    exact ⟨by rw [← e₁]; exact mm (Nat.zero_le _) hi, (mm hi le_rfl).trans e₂⟩
  have tt (i : ℕ) (hi : i ≤ n) : t n-t i ≤ T := sub_le_sub e₂ (mid i hi).1
  have Js := backward_euler_tests_uniform_jets U h n f fs fc A0 B0 D0 D0 Ad B'
    (fun i hi ↦ sub_nonneg.mpr (mono i hi)) (fun i _ ↦ Vs' (t i)) (fun i _ ↦ Vc' (t i))
    (fun i hi z ↦ (bd (t i) (mid i (Nat.le_of_lt hi)) z).2)
    (fun i hi y z ↦ lipV (t i) (mid i (Nat.le_of_lt hi)) z y)
    t (fun _ _ ↦ rfl) T T0 tt
  have G (i) (hi : i ≤ n) : ContDiff ℝ 2 (g i) ∧ HasCompactSupport (g i) ∧
      (∀ z, ‖fderiv ℝ (g i) z‖ ≤ A') ∧
      (∀ z, ‖fderiv ℝ (fderiv ℝ (g i)) z‖ ≤ B'₀) := by
    obtain ⟨s,c,n,L⟩ := Js i hi
    exact ⟨s,c,n,derivative_jet_bound_of_global_lipschitz B'0 L⟩
  have rel (i) (hi : i < n) : ∀ z, g i z = g (i+1) (z+h i • V (t i,z)) :=
    congrFun (backward_euler_test_step U h n f hi)
  have time : Icc (t 0) (t n) ⊆ Icc a b := fun u hu ↦ ⟨e₁ ▸ hu.1,hu.2.trans e₂⟩
  have R := smooth_density_euler_mesh_weak_error rc r0 (Vs.of_le (by norm_num))
    t g A'0 B'0 D0 D0 mono mesh
    (fun i hi ↦ (G i hi).1) (fun i hi ↦ (G i hi).2.1)
    (fun i hi ↦ (G i hi).2.2.1) (fun i hi ↦ (G i hi).2.2.2)
    (fun u hu z ↦ (bd u (time hu) z).1) (fun u hu z ↦ (bd u (time hu) z).2)
    (fun u hu w hw z ↦ lipT u (time hu) w (time hw) z) rel
    (fun u hu ↦ pμ u (time hu)) (fun g gs gc u hu ↦ w g gs gc u (time hu))
  have gn : g n = f := by simp [g,backwardEulerTest,backwardEulerIterate]
  change |(∫ z, g n z ∂μ (t n))-(∫ z, g n (eulerMeshPoint V t z n) ∂μ (t 0))| ≤ _ at R
  rwa [gn,e₁] at R

#print axioms smooth_density_euler_weak_error_uniform_test_jets
end
end WassersteinHarmonicMapUniqueness
