import MathProofs.WassersteinCanonicalSurfaceSupport
import MathProofs.WassersteinCanonicalConePoleComparison
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Explicit analytical inputs still needed for the Lipschitz
small-set estimate: one fixed pole's local reverse Hölder inequality,
and its actual boundary change-of-pole comparison with corkscrews.
Neither statement is introduced as an axiom. -/
open Set Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

def FixedPoleSurfaceL2ReverseHolder {Ω : Set E} (μ : Measure E) : Prop :=
  ∃ Q > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
    ∃ (k : E → ℝ) (hk : MemLp k 2 ((sourceSurface Ω).restrict (closedBall y r))),
      ‖hk.toLp k‖ * Real.sqrt ((sourceSurface Ω).real (closedBall y r)) ≤
        Q*μ.real (closedBall y r) ∧
      ∀ J, MeasurableSet J → J ⊆ closedBall y r → μ.real J = ∫ x in J, k x ∂sourceSurface Ω

theorem fixedPoleSurfaceL2ReverseHolder_of_rnDeriv_square {Ω : Set E} {μ : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure (sourceSurface Ω)]
    (ac : μ ≪ sourceSurface Ω) {Q r₀ : ℝ} (Q0 : 0 < Q) (r0 : 0 < r₀)
    (h : ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      let k := fun x ↦ (μ.rnDeriv (sourceSurface Ω) x).toReal
      let D := closedBall y r
      MemLp k 2 ((sourceSurface Ω).restrict D) ∧
        (∫ x in D, (k x)^2 ∂sourceSurface Ω)*(sourceSurface Ω).real D ≤
          (Q*μ.real D)^2) :
    FixedPoleSurfaceL2ReverseHolder (Ω:=Ω) μ := by
  refine ⟨Q,Q0,r₀,r0,?_⟩
  intro y hy r hr
  obtain ⟨hk,bd⟩ := h y hy r hr
  let k := fun x ↦ (μ.rnDeriv (sourceSurface Ω) x).toReal
  refine ⟨k,hk,?_,?_⟩
  · apply normalized_L2_bound_of_square_bound hk (mul_nonneg Q0.le measureReal_nonneg)
    rw [real_L2_norm_sq_eq_integral_memLp hk]
    exact bd
  · intro J _ _
    exact (Measure.setIntegral_toReal_rnDeriv ac J).symm

def CorkscrewFixedPoleUpperComparison {Ω : Set E}
    (κ : Kernel Ω (frontier Ω)) (p : Ω) : Prop :=
  ∀ θ > (0:ℝ), ∃ H > (0:ℝ), ∃ r₀ > (0:ℝ),
    ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀, ∀ z : Ω, dist (z:E) y ≤ r/8 →
      θ*r ≤ infDist (z:E) Ωᶜ → ∀ J, MeasurableSet J → J ⊆ closedBall y r →
      (ambientHarmonicFiber κ z).real J ≤
        H*((ambientHarmonicFiber κ p).real J / (ambientHarmonicFiber κ p).real (closedBall y r))

theorem FixedPoleSurfaceL2ReverseHolder.local_density {Ω : Set E} {μ : Measure E}
    (h : FixedPoleSurfaceL2ReverseHolder (Ω:=Ω) μ) : LocalSurfaceDensityOnCaps (Ω:=Ω) μ := by
  obtain ⟨_,_,r₀,r0,h⟩ := h
  refine ⟨r₀,r0,?_⟩
  intro y hy r hr
  obtain ⟨k,hk,_,hr⟩ := h y hy r hr
  exact ⟨k,hk,hr⟩

theorem ambientHarmonicFiber.real_map_subtype {Ω : Set E}
    (κ : Kernel Ω (frontier Ω)) (x : Ω) {J : Set E} (Jm : MeasurableSet J) :
    (ambientHarmonicFiber κ x).real J =
      (κ x).real ((Subtype.val : frontier Ω → E) ⁻¹' J) := by
  unfold Measure.real ambientHarmonicFiber
  rw [Measure.map_apply measurable_subtype_coe Jm]

set_option maxHeartbeats 2100000 in
theorem canonical_rigid_moving_cap_power_of_change_of_pole_and_reverse_holder {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty)
    (con : IsPreconnected Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {B : ℝ} (B0 : 0 ≤ B) (sub : Ω ⊆ closedBall 0 B)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (p : Ω) (rh : FixedPoleSurfaceL2ReverseHolder (Ω:=Ω) (ambientHarmonicFiber κ p))
    (cp : CorkscrewFixedPoleUpperComparison κ p)
    {A M : ℝ} (A1 : 1 ≤ A) (M0 : 0 < M) :
    (∀ x, ambientHarmonicFiber κ x ≪ sourceSurface Ω) ∧
    ∃ C > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ y ∈ frontier Ω, ∀ x : Ω,
      dist (x:E) y ≤ M*infDist (x:E) Ωᶜ → A*dist (x:E) y < r₀ →
      ∀ J, MeasurableSet J → J ⊆ closedBall y (A*dist (x:E) y) →
        (ambientHarmonicFiber κ x).real J ≤
          C*((sourceSurface Ω).real J / (sourceSurface Ω).real (closedBall y (A*dist (x:E) y)))^(1/2:ℝ) := by
  let σ := sourceSurface Ω
  let ν := ambientHarmonicFiber κ p
  letI : IsFiniteMeasure σ := sourceSurface_finite_of_rigid_lipschitz oΩ bΩ ne ch
  have acp := ambientHarmonicFiber_ac_of_local_surface_density oΩ bΩ ne ch κ p rh.local_density
  refine ⟨fun x ↦ (ambient_canonical_harmonic_pole_ac oΩ con B0 sub κ rep x p).trans acp,?_⟩
  obtain ⟨N,N0,θ,θ0,r₁,r10,poles⟩ :=
    canonical_rigid_moving_cap_corkscrew_comparison oΩ bΩ ne ch B0 sub κ rep A1 M0
  obtain ⟨H,H0,r₂,r20,compare⟩ := cp θ θ0
  obtain ⟨Q,Q0,r₃,r30,reverse⟩ := rh
  obtain ⟨c,c0,_,_,r₄,r40,surface⟩ := bounded_rigid_sourceSurface_cap_scale oΩ bΩ ch
  let r₀ := min (min r₁ r₂) (min r₃ r₄)
  have r0 : 0 < r₀ := lt_min (lt_min r10 r20) (lt_min r30 r40)
  refine ⟨N*H*Q,by positivity,r₀,r0,?_⟩
  intro y hy x hx hr J Jm JD
  let r := A*dist (x:E) y
  let D := closedBall y r
  have hr₁ : r < r₁ := hr.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hr₂ : r < r₂ := hr.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hr₃ : r < r₃ := hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr₄ : r < r₄ := hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hyout : y ∉ Ω := by
    have h : y ∈ closure Ω \ Ω := by simpa [frontier,oΩ.interior_eq] using hy
    exact h.2
  have dx0 : 0 < dist (x:E) y := dist_pos.mpr (fun eq ↦ hyout (eq ▸ x.property))
  have rp : 0 < r := mul_pos (zero_lt_one.trans_le A1) dx0
  obtain ⟨z,zy,zd,comp⟩ := poles y hy x hx hr₁
  obtain ⟨k,hk,bnd,density⟩ := reverse y hy r ⟨rp,hr₃⟩
  have νD : 0 < ν.real D := canonical_rigid_surface_cap_mass_pos oΩ bΩ con ch B0 sub κ rep p hy rp
  have σD : 0 < σ.real D :=
    (mul_pos c0 (pow_pos rp _)).trans_le (surface y hy r ⟨rp,hr₄⟩).1
  have dom (I : Set E) (Im : MeasurableSet I) (ID : I ⊆ D) :
      (ambientHarmonicFiber κ x).real I ≤ (N*H)*(ν.real I/ν.real D) := by
    have cmp := (comp ((Subtype.val : frontier Ω → E) ⁻¹' I) (measurable_subtype_coe Im)).1
    rw [← ambientHarmonicFiber.real_map_subtype κ x Im,← ambientHarmonicFiber.real_map_subtype κ z Im] at cmp
    exact cmp.trans ((mul_le_mul_of_nonneg_left (compare y hy r ⟨rp,hr₂⟩ z zy zd I Im ID) N0.le).trans_eq
      (by ring))
  exact cap_power_control_of_change_of_pole_reverse_holder σD νD hk
    (mul_nonneg N0.le H0.le) bnd density dom J Jm JD

#print axioms fixedPoleSurfaceL2ReverseHolder_of_rnDeriv_square
#print axioms canonical_rigid_moving_cap_power_of_change_of_pole_and_reverse_holder
end
end WassersteinHarmonicMapUniqueness
