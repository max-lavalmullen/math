import MathProofs.WassersteinEulerConfinedLimit
import MathProofs.WassersteinEulerEndpointCoupling
import MathProofs.WassersteinEulerActionLimit
import MathProofs.WassersteinPhaseEuclideanWeak

/-! The sharp dynamic bound for smooth regularized laws follows by
coupling Euler endpoints, then taking both verified mesh limits. -/
open MeasureTheory MeasureTheory.Measure Set Filter Function
open scoped ENNReal ContDiff Topology Interval
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2100000
variable {q : ℕ}
local notation "Y" => Coord q
local notation "P" => (ℝ×Y)
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "T" => phaseCoordinatesToEuclidean q

theorem euler_mesh_euclidean_displacement (V : P → Y) (t : ℕ → ℝ) (x : Y) (n : ℕ) :
    T (eulerMeshPoint V t x n)-T x =
      ∑ i ∈ Finset.range n, (t (i+1)-t i) • T (V (t i,eulerMeshPoint V t x i)) := by
  induction n with
  | zero => simp [eulerMeshPoint]
  | succ i ih =>
    rw [Finset.sum_range_succ,← ih]
    rw [eulerMeshPoint,map_add,map_smul]
    abel

theorem smooth_density_confined_endpoint_action {r : P → ℝ} (rc : Continuous r)
    (r0 : ∀ x, 0 ≤ r x) {V : P → Y} (Vs : ContDiff ℝ 2 V)
    {S : Set Y} (cS : IsCompact S) (sup : tsupport V ⊆ univ ×ˢ S)
    {a b : ℝ} (ab : a ≤ b) {K : Set Y} (cK : IsCompact K) :
    let μ (u : ℝ) : Measure Y := volume.withDensity (fun z ↦ ENNReal.ofReal (r (u,z)))
    (∀ u ∈ Icc a b, IsProbabilityMeasure (μ u)) →
    μ a Kᶜ = 0 → μ b Kᶜ = 0 →
    (∀ g : Y → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∀ u ∈ Icc a b,
      HasDerivAt (fun w ↦ ∫ z, g z*r (w,z) ∂volume)
        (∫ z, r (u,z)*fderiv ℝ g z (V (u,z)) ∂volume) u) →
    ∃ (L : Set Y), IsCompact L ∧ ∃ u v : ProbabilityMeasure L,
      confinedLaw u = μ a ∧ confinedLaw v = μ b ∧
      confinedProbabilityDist u v^2 ≤ (b-a)*
        (∫ t in Ioc a b, ∫ z, ‖dualEuclidean q (V (t,z))‖^2 ∂μ t) := by
  intro μ pm ka kb w
  obtain ⟨L,cL,u,v,seq,su,sv,sseq,_,lim⟩ :=
    smooth_density_euler_confined_limit rc r0 Vs cS sup ab cK pm ka kb w
  refine ⟨L,cL,u,v,su,sv,?_⟩
  let t (n : ℕ) := equalEulerGrid a b n
  let h (n : ℕ) := (b-a)/((n:ℝ)+1)
  let p (n i : ℕ) (z : Y) := eulerMeshPoint V (t n) z i
  let U (n i : ℕ) (z : Y) : H := T (V (t n i,p n i z))
  let E (n : ℕ) := ∑ i ∈ Finset.range (n+1), h n*(∫ z, ‖U n i z‖^2 ∂μ a)
  have st (n i : ℕ) : t n (i+1)-t n i = h n := equal_euler_grid_step a b n i
  letI : IsProbabilityMeasure (μ a) := pm _ ⟨le_rfl,ab⟩
  obtain ⟨C,C0,bd⟩ := compact_time_drift_jet_bound (a:=a) (b:=b) cS Vs sup
  let T₀ : Y →L[ℝ] H := (T).toContinuousLinearMap
  have bounded (n i : ℕ) (hi : i < n+1) (z : Y) :
      ‖U n i z‖ ≤ ‖T₀‖*C := by
    have hn : 0 < (n:ℝ)+1 := by positivity
    have mh : 0 ≤ h n := div_nonneg (sub_nonneg.mpr ab) hn.le
    have ii : (i:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast Nat.le_of_lt hi
    have B : (i:ℝ)*h n ≤ b-a := by
      simpa only [h,mul_div_cancel₀ _ hn.ne'] using mul_le_mul_of_nonneg_right ii mh
    have ti : t n i ∈ Icc a b := ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) mh),
      by change a+(i:ℝ)*h n ≤ b; linarith⟩
    exact (T₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bd _ ti _).1 (norm_nonneg _))
  have iU (n i : ℕ) (hi : i < n+1) : Integrable (fun z ↦ ‖U n i z‖^2) (μ a) := by
    have c : Continuous (U n i) := (T).continuous.comp (Vs.continuous.comp
      (continuous_const.prodMk (euler_mesh_particle_map_continuous Vs.continuous _ _)))
    apply Integrable.of_bound (c.norm.pow _).aestronglyMeasurable ((‖T₀‖*C)^2)
    refine ae_of_all _ fun z ↦ ?_
    change ‖‖U n i z‖^2‖ ≤ (‖T₀‖*C)^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (bounded n i hi z) 2
  have R (n : ℕ) : confinedProbabilityDist u (seq n)^2 ≤ (b-a)*E n := by
    have HH : ∀ i ∈ Finset.range (n+1), 0 ≤ h n := fun _ _ ↦
      div_nonneg (sub_nonneg.mpr ab) (by positivity)
    have disp (z : Y) : dualEuclidean q (p n (n+1) z)-dualEuclidean q z =
        ∑ i ∈ Finset.range (n+1), h n • U n i z := by
      have B := euler_mesh_euclidean_displacement V (t n) z (n+1)
      simp_rw [st] at B
      exact B
    have B := confined_euler_coupling_upper (μ a) cL u (seq n) measurable_id
      (euler_mesh_particle_map_continuous Vs.continuous _ _).measurable
      (by rw [Measure.map_id,su]) (sseq n).symm (Finset.range (n+1)) (fun _ ↦ h n) HH
      (U n) (fun i hi ↦ iU n i (Finset.mem_range.mp hi)) (ae_of_all _ disp)
    change confinedProbabilityDist u (seq n)^2 ≤
      (∑ _ ∈ Finset.range (n+1), h n)*E n at B
    rwa [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ,show ((n:ℝ)+1)*h n=b-a from
      mul_div_cancel₀ _ (by positivity)] at B
  have eLim := smooth_density_equal_euler_action_tendsto rc r0 Vs cS sup ab pm w
  have ee : Tendsto (fun n ↦ (b-a)*E n) atTop
      (𝓝 ((b-a)*(∫ t in a..b, ∫ z, ‖dualEuclidean q (V (t,z))‖^2 ∂μ t))) :=
    eLim.const_mul _
  rw [← intervalIntegral.integral_of_le ab]
  exact le_of_tendsto_of_tendsto lim ee (Eventually.of_forall R)

#print axioms euler_mesh_euclidean_displacement
#print axioms smooth_density_confined_endpoint_action
end
end WassersteinHarmonicMapUniqueness
