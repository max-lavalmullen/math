import MathProofs.WassersteinEulerBackwardRecursion
import MathProofs.WassersteinCompactDriftBounds
import MathProofs.WassersteinFinitePhaseDerivative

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

theorem compact_drift_slice_jets {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set Y} (cS : IsCompact S) {a b : ℝ} {V : P → G} (Vs : ContDiff ℝ 2 V)
    (sup : tsupport V ⊆ univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ t, ContDiff ℝ 2 (fun z : Y ↦ V (t,z))) ∧
      (∀ t, HasCompactSupport (fun z : Y ↦ V (t,z))) ∧
      (∀ t ∈ Icc a b, ∀ z, ‖V (t,z)‖ ≤ C ∧ ‖fderiv ℝ (fun z : Y ↦ V (t,z)) z‖ ≤ C) ∧
      (∀ t ∈ Icc a b, ∀ y z : Y,
        ‖fderiv ℝ (fun z : Y ↦ V (t,z)) y-fderiv ℝ (fun z : Y ↦ V (t,z)) z‖ ≤ C*‖y-z‖) ∧
      ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, ∀ z, ‖V (t,z)-V (u,z)‖ ≤ C*|t-u| := by
  obtain ⟨C₁,hC₁,jets⟩ := compact_time_drift_jet_bound (a:=a) (b:=b) cS Vs sup
  obtain ⟨C₂,hC₂,lip⟩ := compact_time_drift_uniform_lipschitz (a:=a) (b:=b) cS Vs sup
  let C := max C₁ C₂
  let R : Y →L[ℝ] P := (0 : Y →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Y)
  have nR : ‖R‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound R (by norm_num) ?_
    intro z
    change ‖((0:ℝ),z)‖ ≤ 1*‖z‖
    simp [Prod.norm_def]
  have D (t : ℝ) (z : Y) : fderiv ℝ (fun z : Y ↦ V (t,z)) z =
      (fderiv ℝ V (t,z)).comp R := by
    exact (((Vs.differentiable (by norm_num) _).hasFDerivAt).comp z
      (hasFDerivAt_prodMk_right t z)).fderiv
  have sm (t : ℝ) : ContDiff ℝ 2 (fun z : Y ↦ V (t,z)) :=
    Vs.comp (contDiff_const.prodMk contDiff_id)
  have sc (t : ℝ) : HasCompactSupport (fun z : Y ↦ V (t,z)) := by
    apply cS.of_isClosed_subset isClosed_closure
    apply closure_minimal _ cS.isClosed
    exact fun z hz ↦ (sup (subset_closure hz)).2
  have cd (t) (ht : t ∈ Icc a b) (z : Y) : ‖fderiv ℝ (fun z : Y ↦ V (t,z)) z‖ ≤ C := by
    rw [D]
    refine ((fderiv ℝ V (t,z)).opNorm_comp_le _).trans ?_
    exact ((mul_le_mul (jets t ht z).2.1 nR (norm_nonneg _) hC₁).trans_eq (mul_one _)).trans
      (le_max_left _ _)
  refine ⟨C,hC₁.trans (le_max_left _ _),sm,sc,fun t ht z ↦
    ⟨(jets t ht z).1.trans (le_max_left _ _),cd t ht z⟩,?_,?_⟩
  · intro t ht y z
    rw [D,D,← ContinuousLinearMap.sub_comp]
    have H0 := (lip (t,z) ⟨ht,mem_univ _⟩ (t,y) ⟨ht,mem_univ _⟩).2
    have H1 : ‖fderiv ℝ V (t,y)-fderiv ℝ V (t,z)‖ ≤ C₂*‖y-z‖ := by
      simpa [Prod.norm_def,Prod.mk_sub_mk] using H0
    calc
      _ ≤ ‖fderiv ℝ V (t,y)-fderiv ℝ V (t,z)‖*‖R‖ := (fderiv ℝ V (t,y)-fderiv ℝ V (t,z)).opNorm_comp_le R
      _ ≤ (C₂*‖y-z‖)*1 := mul_le_mul H1 nR (norm_nonneg _) (mul_nonneg hC₂ (norm_nonneg _))
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · intro t ht u hu z
    have H0 := (lip (u,z) ⟨hu,mem_univ _⟩ (t,z) ⟨ht,mem_univ _⟩).1
    have H1 : ‖V (t,z)-V (u,z)‖ ≤ C₂*|t-u| := by
      simpa [Prod.norm_def,Prod.mk_sub_mk,Real.norm_eq_abs,abs_nonneg] using H0
    exact H1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

theorem smooth_density_euler_uniform_weak_error {r : P → ℝ} (rc : Continuous r)
    (r0 : ∀ x, 0 ≤ r x) {V : P → Y} (Vs : ContDiff ℝ 2 V)
    {S : Set Y} (cS : IsCompact S) (sup : tsupport V ⊆ univ ×ˢ S)
    {a b : ℝ} (ab : a ≤ b) {f : Y → ℝ} (fs : ContDiff ℝ 2 f) (fc : HasCompactSupport f) :
    let μ (u : ℝ) : Measure Y := volume.withDensity (fun z ↦ ENNReal.ofReal (r (u,z)))
    (∀ u ∈ Icc a b, IsProbabilityMeasure (μ u)) →
    (∀ g : Y → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∀ u ∈ Icc a b,
      HasDerivAt (fun w ↦ ∫ z, g z*r (w,z) ∂volume)
        (∫ z, r (u,z)*fderiv ℝ g z (V (u,z)) ∂volume) u) →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ n (t : ℕ → ℝ) (m : ℝ), t 0 = a → t n = b →
      (∀ i < n, t i ≤ t (i+1)) → (∀ i < n, t (i+1)-t i ≤ m) →
      |(∫ z, f z ∂μ b)-(∫ z, f (eulerMeshPoint V t z n) ∂μ a)| ≤ C*m*(b-a) := by
  intro μ pμ w
  obtain ⟨D,D0,Vs',Vc',bd,lipV,lipT⟩ := compact_drift_slice_jets (a:=a) (b:=b) cS Vs sup
  have F : ContDiff ℝ 1 (fderiv ℝ f) := fs.fderiv_right (by norm_num)
  obtain ⟨A,Ad⟩ := compact_fun_uniform_norm_bound F.continuous (fc.fderiv ℝ)
  obtain ⟨B,Bd⟩ := compact_fun_uniform_norm_bound (F.continuous_fderiv le_rfl) ((fc.fderiv ℝ).fderiv ℝ)
  have A0 : 0 ≤ A := (norm_nonneg _).trans (Ad 0)
  have B0 : 0 ≤ B := (norm_nonneg _).trans (Bd 0)
  have B' (y z : Y) : ‖fderiv ℝ f z-fderiv ℝ f y‖ ≤ B*‖z-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
      (fun z _ ↦ F.differentiable_one z) (fun z _ ↦ Bd z) convex_univ (mem_univ y) (mem_univ z)
  let T := b-a
  let A' := A*Real.exp (D*T)
  let B'₀ := Real.exp (2*D*T)*(B+A*D*T)
  have T0 : 0 ≤ T := sub_nonneg.mpr ab
  have A'0 : 0 ≤ A' := by unfold A'; positivity
  have B'0 : 0 ≤ B'₀ := by unfold B'₀; positivity
  refine ⟨A'*D+B'₀*D^2+A'*D*D/2,by positivity,?_⟩
  intro n t m e₁ e₂ mono mesh
  let h (i : ℕ) := t (i+1)-t i
  let U (i : ℕ) (z : Y) := V (t i,z)
  let g := backwardEulerTest U h n f
  have mm {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) : t i ≤ t j := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih => exact (ih (Nat.le_of_succ_le jn)).trans (mono j jn)
  have mid (i : ℕ) (hi : i ≤ n) : t i ∈ Icc a b := by
    rw [← e₁,← e₂]
    exact ⟨mm (Nat.zero_le _) hi,mm hi le_rfl⟩
  have tt (i : ℕ) (hi : i ≤ n) : t n-t i ≤ T := e₂ ▸ sub_le_sub_left (mid i hi).1 b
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
  have time : Icc (t 0) (t n) = Icc a b := by rw [e₁,e₂]
  have R := smooth_density_euler_mesh_weak_error rc r0 (Vs.of_le (by norm_num))
    t g A'0 B'0 D0 D0 mono mesh
    (fun i hi ↦ (G i hi).1) (fun i hi ↦ (G i hi).2.1)
    (fun i hi ↦ (G i hi).2.2.1) (fun i hi ↦ (G i hi).2.2.2)
    (fun u hu z ↦ (bd u (time ▸ hu) z).1) (fun u hu z ↦ (bd u (time ▸ hu) z).2)
    (fun u hu w hw z ↦ lipT u (time ▸ hu) w (time ▸ hw) z) rel
    (fun u hu ↦ pμ u (time ▸ hu)) (fun g gs gc u hu ↦ w g gs gc u (time ▸ hu))
  have gn : g n = f := by simp [g,backwardEulerTest,backwardEulerIterate]
  change |(∫ z, g n z ∂μ (t n))-(∫ z, g n (eulerMeshPoint V t z n) ∂μ (t 0))| ≤ _ at R
  rwa [gn,e₂,e₁] at R

#print axioms compact_drift_slice_jets
#print axioms smooth_density_euler_uniform_weak_error
end
end WassersteinHarmonicMapUniqueness
