import MathProofs.WassersteinCanonicalLocalHolderBridge

/-! Classroom versions of change of pole and reverse Hölder are
usually stated on open surface balls. The checked martingale/Poisson
interface uses closed caps. This bridge works without assuming that
metric spheres have zero harmonic or surface measure. -/
open Set Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem open_source_fixed_pole_outside_enlarged_caps {Ω : Set E} (oΩ : IsOpen Ω)
    (p : Ω) {A : ℝ} (A0 : 0 < A) :
    ∃ R > (0:ℝ), ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 R, A*r < dist (p:E) y := by
  obtain ⟨δ,δ0,sub⟩ := Metric.isOpen_iff.mp oΩ (p:E) p.property
  refine ⟨δ/A,div_pos δ0 A0,?_⟩
  intro y hy r hr
  have yout : y ∉ Ω := by
    have q : y ∈ closure Ω \ Ω := by simpa [frontier,oΩ.interior_eq] using hy
    exact q.2
  have bd : δ ≤ dist (p:E) y := by
    by_contra! d
    exact yout (sub (show dist y (p:E) < δ by rwa [dist_comm]))
  have e : A*(δ/A) = δ := by field_simp [A0.ne']
  exact ((mul_lt_mul_of_pos_left hr.2 A0).trans_le (by rw [e]; exact bd))

theorem fixedPoleSurfaceL2ReverseHolder_of_open_caps {Ω : Set E} {μ : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure (sourceSurface Ω)]
    (ac : μ ≪ sourceSurface Ω)
    {Q H R : ℝ} (Q0 : 0 < Q) (H0 : 0 < H) (R0 : 0 < R)
    (rh : ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 R,
      let k := fun x ↦ (μ.rnDeriv (sourceSurface Ω) x).toReal
      let D := ball y r
      MemLp k 2 ((sourceSurface Ω).restrict D) ∧
        (∫ x in D, (k x)^2 ∂sourceSurface Ω)*(sourceSurface Ω).real D ≤
          (Q*μ.real D)^2)
    (doubling : ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 R,
      μ.real (ball y (2*r)) ≤ H*μ.real (ball y r)) :
    FixedPoleSurfaceL2ReverseHolder (Ω:=Ω) μ := by
  apply fixedPoleSurfaceL2ReverseHolder_of_rnDeriv_square ac
    (Q:=Q*H) (r₀:=R/2) (mul_pos Q0 H0) (half_pos R0)
  intro y hy r hr
  let σ := sourceSurface Ω
  let k := fun x ↦ (μ.rnDeriv σ x).toReal
  let D := closedBall y r
  let U := ball y (2*r)
  have DU : D ⊆ U := closedBall_subset_ball (by linarith [hr.1])
  have op : 2*r ∈ Ioo (0:ℝ) R := ⟨mul_pos (by norm_num) hr.1,by linarith [hr.2]⟩
  obtain ⟨hk,hrh⟩ := rh y hy (2*r) op
  change MemLp k 2 (σ.restrict D) ∧
    (∫ x in D, k x^2 ∂σ)*σ.real D ≤ ((Q*H)*μ.real D)^2
  refine ⟨hk.mono_measure (Measure.restrict_mono_set _ DU),?_⟩
  have ib : (∫ x in D, k x^2 ∂σ) ≤ ∫ x in U, k x^2 ∂σ :=
    setIntegral_mono_set hk.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
      (ae_of_all _ fun _ hx ↦ DU hx)
  have imb : 0 ≤ ∫ x in D, k x^2 ∂σ := integral_nonneg fun _ ↦ sq_nonneg _
  have ub : μ.real U ≤ H*μ.real D := (doubling y hy r ⟨hr.1,by linarith [hr.2]⟩).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono ball_subset_closedBall) H0.le)
  have su : Q*μ.real U ≤ (Q*H)*μ.real D := by
    calc
      _ ≤ Q*(H*μ.real D) := mul_le_mul_of_nonneg_left ub Q0.le
      _ = _ := by ring
  exact (mul_le_mul ib (measureReal_mono DU) measureReal_nonneg (imb.trans ib)).trans
    (hrh.trans (pow_le_pow_left₀ (mul_nonneg Q0.le measureReal_nonneg) su _))

theorem corkscrewFixedPoleUpperComparison_of_open_caps {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (con : IsPreconnected Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω)
    {B : ℝ} (B0 : 0 ≤ B) (sub : Ω ⊆ closedBall 0 B)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ) (p : Ω)
    (openCmp : ∀ θ > (0:ℝ), ∃ H > (0:ℝ), ∃ r₀ > (0:ℝ),
      ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀, ∀ z : Ω, dist (z:E) y ≤ r/8 →
        θ*r ≤ infDist (z:E) Ωᶜ → ∀ J, MeasurableSet J → J ⊆ ball y r →
        (ambientHarmonicFiber κ z).real J ≤
          H*((ambientHarmonicFiber κ p).real J / (ambientHarmonicFiber κ p).real (ball y r))) :
    CorkscrewFixedPoleUpperComparison κ p := by
  intro θ θ0
  obtain ⟨H,H0,R,R0,cmp⟩ := openCmp (θ/2) (half_pos θ0)
  refine ⟨H,H0,R/2,half_pos R0,?_⟩
  intro y hy r hr z zy zd J Jm JD
  have wide : r < 2*r := by linarith [hr.1]
  have r2 : 2*r ∈ Ioo (0:ℝ) R := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have zy' : dist (z:E) y ≤ (2*r)/8 := by linarith [hr.1]
  have zd' : (θ/2)*(2*r) ≤ infDist (z:E) Ωᶜ := by convert zd using 1; ring
  letI := ambientHarmonicFiber_probability κ p
  have νD := canonical_rigid_surface_cap_mass_pos oΩ bΩ con ch B0 sub κ rep p hy hr.1
  have dm := measureReal_mono (μ:=ambientHarmonicFiber κ p) (closedBall_subset_ball wide : closedBall y r ⊆ ball y (2*r))
  exact (cmp y hy (2*r) r2 z zy' zd' J Jm (JD.trans (closedBall_subset_ball wide))).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left measureReal_nonneg νD dm) H0.le)

#print axioms open_source_fixed_pole_outside_enlarged_caps
#print axioms fixedPoleSurfaceL2ReverseHolder_of_open_caps
#print axioms corkscrewFixedPoleUpperComparison_of_open_caps
end
end WassersteinHarmonicMapUniqueness
