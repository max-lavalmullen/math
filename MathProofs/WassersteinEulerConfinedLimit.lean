import MathProofs.WassersteinEulerWeakConvergence
import MathProofs.WassersteinEulerEqualMeshLimit
import MathProofs.WassersteinEulerParticleSupport
import MathProofs.WassersteinCompactSmoothWeakLimit
import MathProofs.WassersteinTimeMollificationLimit

/-! Equal-step Euler endpoints converge to the true smooth density in
the confined Wasserstein metric, on one compact state space. -/
open MeasureTheory MeasureTheory.Measure Set Filter Function
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1800000
variable {q : ℕ}
local notation "Y" => Coord q
local notation "P" => (ℝ×Y)

theorem smooth_density_euler_confined_limit {r : P → ℝ} (rc : Continuous r)
    (r0 : ∀ x, 0 ≤ r x) {V : P → Y} (Vs : ContDiff ℝ 2 V)
    {S : Set Y} (cS : IsCompact S) (sup : tsupport V ⊆ univ ×ˢ S)
    {a b : ℝ} (ab : a ≤ b) {K : Set Y} (cK : IsCompact K) :
    let μ (u : ℝ) : Measure Y := volume.withDensity (fun z ↦ ENNReal.ofReal (r (u,z)))
    (∀ u ∈ Icc a b, IsProbabilityMeasure (μ u)) →
    μ a Kᶜ = 0 → μ b Kᶜ = 0 →
    (∀ g : Y → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∀ u ∈ Icc a b,
      HasDerivAt (fun w ↦ ∫ z, g z*r (w,z) ∂volume)
        (∫ z, r (u,z)*fderiv ℝ g z (V (u,z)) ∂volume) u) →
    ∃ (K' : Set Y), IsCompact K' ∧ ∃ (u v : ProbabilityMeasure K')
      (seq : ℕ → ProbabilityMeasure K'),
        confinedLaw u = μ a ∧ confinedLaw v = μ b ∧
        (∀ n, confinedLaw (seq n) = (μ a).map
          (fun z ↦ eulerMeshPoint V (equalEulerGrid a b n) z (n+1))) ∧
        Tendsto seq atTop (𝓝 v) ∧ Tendsto (fun n ↦ confinedProbabilityDist u (seq n)^2)
          atTop (𝓝 (confinedProbabilityDist u v^2)) := by
  intro μ pμ ka kb ww
  obtain ⟨R,hR,Kle⟩ := cK.isBounded.subset_closedBall_lt 0 (0:Y)
  obtain ⟨M,M0,bd⟩ := compact_time_drift_jet_bound (a:=a) (b:=b) cS Vs sup
  let K' := Metric.closedBall (0:Y) (R+M*(b-a))
  have cK' : IsCompact K' := isCompact_closedBall _ _
  have ne : K'.Nonempty := ⟨0, Metric.mem_closedBall_self (add_nonneg hR.le (mul_nonneg M0 (sub_nonneg.mpr ab)))⟩
  have incl : Metric.closedBall (0:Y) R ⊆ K' :=
    Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (mul_nonneg M0 (sub_nonneg.mpr ab)))
  have mA : ∀ᵐ x ∂μ a, x ∈ Metric.closedBall 0 R :=
    (show ∀ᵐ x ∂μ a, x ∈ K from ae_iff.mpr ka).mono Kle
  have mA' : μ a K'ᶜ = 0 := ae_iff.mp (mA.mono incl)
  have mB' : μ b K'ᶜ = 0 :=
    ae_iff.mp ((show ∀ᵐ x ∂μ b, x ∈ K from ae_iff.mpr kb).mono (Kle.trans incl))
  letI : IsProbabilityMeasure (μ a) := pμ _ ⟨le_rfl,ab⟩
  letI : IsProbabilityMeasure (μ b) := pμ _ ⟨ab,le_rfl⟩
  let F (n : ℕ) (z : Y) := eulerMeshPoint V (equalEulerGrid a b n) z (n+1)
  have mF (n) : Measurable (F n) := (euler_mesh_particle_map_continuous Vs.continuous _ _).measurable
  let d (n : ℕ) : Measure Y := (μ a).map (F n)
  letI pp (n : ℕ) : IsProbabilityMeasure (d n) := isProbabilityMeasure_map (mF n).aemeasurable
  have sn (n : ℕ) : d n K'ᶜ = 0 := by
    let t := equalEulerGrid a b n
    have mono (i : ℕ) (_ : i < n+1) : t i ≤ t (i+1) := by
      apply sub_nonneg.mp
      exact (equal_euler_grid_step a b n i) ▸ (show 0 ≤ (b-a)/((n:ℝ)+1) from
        div_nonneg (sub_nonneg.mpr ab) (by positivity))
    have mid (i : ℕ) (hi : i < n+1) : t i ∈ Icc a b := by
      unfold t equalEulerGrid
      have hi' : (i:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast Nat.le_of_lt hi
      have tn : 0 < (n:ℝ)+1 := by positivity
      have d0 : 0 ≤ b-a := sub_nonneg.mpr ab
      refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
      have m := mul_le_mul_of_nonneg_right hi' (div_nonneg d0 tn.le)
      rw [mul_div_cancel₀ (b-a) tn.ne'] at m
      linarith
    have LL := euler_mesh_pushforward_ball Vs.continuous t mono
      (fun i hi z ↦ (bd (t i) (mid i hi) z).1) (μ a) mA
    apply ae_iff.mp
    change ∀ᵐ z ∂d n, z ∈ K'
    change ∀ᵐ z ∂d n, z ∈ Metric.closedBall (0:Y) (R+M*(b-a))
    simpa only [t,equal_euler_grid_start,equal_euler_grid_end] using LL
  let u := compactLiftLaw cK' (μ a) mA'
  let v := compactLiftLaw cK' (μ b) mB'
  let seq (n : ℕ) := compactLiftLaw cK' (d n) (sn n)
  have su : confinedLaw u = μ a := confined_compact_lift_law cK' _ _
  have sv : confinedLaw v = μ b := confined_compact_lift_law cK' _ _
  have ss (n : ℕ) : confinedLaw (seq n) = d n := confined_compact_lift_law cK' _ _
  have lim : Tendsto seq atTop (𝓝 v) := by
    apply compact_smooth_moments_imply_weak_limit cK'
    intro f fs fc
    obtain ⟨C,C0,hC⟩ := smooth_density_euler_uniform_weak_error rc r0 Vs cS sup ab
      (fs.of_le (by
        change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        exact WithTop.coe_le_coe.mpr le_top)) fc pμ ww
    have L := equal_euler_expectations_tendsto ab μ V f hC
    simp_rw [ss,sv]
    have eq (n : ℕ) : (∫ z, f z ∂d n) = ∫ z, f (F n z) ∂μ a := by
      exact integral_map (mF n).aemeasurable fs.continuous.aestronglyMeasurable
    simp_rw [eq]
    exact L
  exact ⟨K',cK',u,v,seq,su,sv,ss,lim,
    confined_squared_distance_tendsto_of_weak cK' ne tendsto_const_nhds lim⟩

#print axioms smooth_density_euler_confined_limit
end
end WassersteinHarmonicMapUniqueness
