import MathProofs.WassersteinInteriorCorkscrew
import MathProofs.WassersteinCanonicalPoissonRep
import MathProofs.WassersteinLocalHarmonicPoleComparison

/-! Uniform comparison of canonical harmonic measures at genuinely
interior poles of comparable depth near one Lipschitz boundary point.
This iterates interior Harnack only; it is not a boundary change of
pole (there is no fixed distant reference pole here). -/
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem canonical_rigid_comparable_interior_poles {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {B : ℝ} (B0 : 0 ≤ B) (sub : Ω ⊆ closedBall 0 B)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    {η : ℝ} (η0 : 0 < η) :
    ∃ N > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      ∀ x z : Ω, dist (x:E) y ≤ r → dist (z:E) y ≤ r →
      η*r ≤ infDist (x:E) Ωᶜ → η*r ≤ infDist (z:E) Ωᶜ →
      ∀ S, MeasurableSet S → (κ x).real S ≤ N*(κ z).real S := by
  classical
  obtain ⟨τ,τ0,Λ,_,r₀,r0,paths⟩ := bounded_rigid_interior_three_leg_chains oΩ bΩ ch η0
  obtain ⟨C,C0,H⟩ := canonical_harmonic_local_pole_comparison (d+1)
  obtain ⟨N,N0,cmp⟩ := uniform_comparison_from_interior_three_leg_chains (Ω:=Ω) (Λ:=Λ) (C:=C) τ0
  refine ⟨N,N0,r₀,r0,?_⟩
  intro y hy r hr x z xy zy xd zd S Sm
  let f (w : E) : ℝ := if hw : w ∈ Ω then (κ ⟨w,hw⟩).real S else 0
  have step : ∀ u ∈ Ω, ∀ v ∈ Ω, dist u v ≤ τ*r/5 →
      closedBall v (τ*r) ⊆ Ω → f u ≤ (max 1 C)*f v := by
    intro u hu v hv uv vb
    have e : 5*(τ*r/5) = τ*r := by ring
    have p := H oΩ B0 sub (Nat.succ_pos d) κ rep ⟨u,hu⟩ ⟨v,hv⟩ (τ*r/5)
      (div_pos (mul_pos τ0 hr.1) (by norm_num)) uv (by rwa [e]) S Sm
    rw [show f u = (κ ⟨u,hu⟩).real S from dif_pos hu,
      show f v = (κ ⟨v,hv⟩).real S from dif_pos hv]
    exact p.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) measureReal_nonneg)
  have out := cmp hr.1 (paths y hy r hr x x.property z z.property xy zy xd zd) step
  simpa only [f,dif_pos x.property,dif_pos z.property] using out

theorem canonical_rigid_corkscrew_pole_comparison {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {B : ℝ} (B0 : 0 ≤ B) (sub : Ω ⊆ closedBall 0 B)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    {η : ℝ} (η0 : 0 < η) :
    ∃ N > (0:ℝ), ∃ θ > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      ∃ z : Ω, dist (z:E) y ≤ r/8 ∧ θ*r ≤ infDist (z:E) Ωᶜ ∧
        ∀ x : Ω, dist (x:E) y ≤ r → η*r ≤ infDist (x:E) Ωᶜ →
          ∀ S, MeasurableSet S → (κ x).real S ≤ N*(κ z).real S ∧
            (κ z).real S ≤ N*(κ x).real S := by
  obtain ⟨θ,θ0,r₀,r0,geo⟩ := bounded_rigid_uniform_interior_corkscrew oΩ bΩ ch
  let η' := min η θ
  have η'0 : 0 < η' := lt_min η0 θ0
  obtain ⟨N,N0,s₀,s0,cmp⟩ := canonical_rigid_comparable_interior_poles oΩ bΩ ch B0 sub κ rep η'0
  refine ⟨N,N0,θ,θ0,min r₀ s₀,lt_min r0 s0,?_⟩
  intro y hy r hr
  have rR := hr.2.trans_le (min_le_left r₀ s₀)
  have rS := hr.2.trans_le (min_le_right r₀ s₀)
  obtain ⟨z,zΩ,zY,zd⟩ := interiorCorkscrew_depth ne θ0 (geo y hy) ⟨hr.1,rR⟩
  refine ⟨⟨z,zΩ⟩,zY,zd,?_⟩
  intro x xy xd S Sm
  have zy : dist z y ≤ r := zY.trans (by linarith [hr.1])
  have xd' : η'*r ≤ infDist (x:E) Ωᶜ :=
    (mul_le_mul_of_nonneg_right (min_le_left η θ) hr.1.le).trans xd
  have zd' : η'*r ≤ infDist z Ωᶜ :=
    (mul_le_mul_of_nonneg_right (min_le_right η θ) hr.1.le).trans zd
  exact ⟨cmp y hy r ⟨hr.1,rS⟩ x ⟨z,zΩ⟩ xy zy xd' zd' S Sm,
    cmp y hy r ⟨hr.1,rS⟩ ⟨z,zΩ⟩ x zy xy zd' xd' S Sm⟩

theorem canonical_rigid_moving_cap_corkscrew_comparison {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {B : ℝ} (B0 : 0 ≤ B) (sub : Ω ⊆ closedBall 0 B)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    {A M : ℝ} (A1 : 1 ≤ A) (M0 : 0 < M) :
    ∃ N > (0:ℝ), ∃ θ > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ y ∈ frontier Ω, ∀ x : Ω,
      dist (x:E) y ≤ M*infDist (x:E) Ωᶜ → A*dist (x:E) y < r₀ →
      ∃ z : Ω, dist (z:E) y ≤ (A*dist (x:E) y)/8 ∧
        θ*(A*dist (x:E) y) ≤ infDist (z:E) Ωᶜ ∧
        ∀ S, MeasurableSet S → (κ x).real S ≤ N*(κ z).real S ∧
          (κ z).real S ≤ N*(κ x).real S := by
  have A0 := zero_lt_one.trans_le A1
  let η := (A*M)⁻¹
  have η0 : 0 < η := by dsimp [η]; positivity
  obtain ⟨N,N0,θ,θ0,r₀,r0,h⟩ :=
    canonical_rigid_corkscrew_pole_comparison oΩ bΩ ne ch B0 sub κ rep η0
  refine ⟨N,N0,θ,θ0,r₀,r0,?_⟩
  intro y hy x hx rS
  have hyout : y ∉ Ω := by
    have t : y ∈ closure Ω \ Ω := by simpa [frontier,oΩ.interior_eq] using hy
    exact t.2
  have dx0 : 0 < dist (x:E) y := dist_pos.mpr (fun e ↦ hyout (e ▸ x.property))
  let r := A*dist (x:E) y
  have rp : 0 < r := mul_pos A0 dx0
  have dx : dist (x:E) y ≤ r := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right A1 dx0.le
  have ident : η*r = dist (x:E) y/M := by
    dsimp [η,r]
    field_simp [A0.ne',M0.ne'] <;> ring
  have dep : η*r ≤ infDist (x:E) Ωᶜ := by
    rw [ident,div_le_iff₀ M0,mul_comm]
    exact hx
  obtain ⟨z,zy,zd,cmp⟩ := h y hy r ⟨rp,rS⟩
  exact ⟨z,zy,zd,cmp x dx dep⟩

#print axioms canonical_rigid_comparable_interior_poles
#print axioms canonical_rigid_corkscrew_pole_comparison
#print axioms canonical_rigid_moving_cap_corkscrew_comparison
end
end WassersteinHarmonicMapUniqueness
