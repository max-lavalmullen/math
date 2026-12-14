import MathProofs.WassersteinDepthWitnessGreenLower
import MathProofs.WassersteinGreenPoleSeparation
import MathProofs.WassersteinExteriorGreenHarmonicComparison
import MathProofs.WassersteinCanonicalLocalHolderBridge

/-! The one-sided change of pole used by the uniqueness reduction.
We compare a nonnegative harmonic extension with the Green function
outside an interior sphere. Interior Harnack supplies the inequality
on the sphere, so a full two-sided boundary Harnack theorem is not
required for this direction. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

set_option maxHeartbeats 2500000 in
theorem canonical_rigid_corkscrew_product_upper_far {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty)
    (con : IsPreconnected Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) {θ : ℝ} (θ0 : 0 < θ) :
    ∃ H > (0:ℝ), ∃ A > 4, ∃ r₀ > 0,
      ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀, ∀ z : Ω, dist (z:E) y ≤ r/8 →
        θ*r ≤ infDist (z:E) Ωᶜ → ∀ p : Ω, A*r < dist (p:E) y →
        ∀ J, MeasurableSet J →
          (ambientHarmonicFiber κ z).real J * (ambientHarmonicFiber κ p).real (closedBall y r) ≤
            H*(ambientHarmonicFiber κ p).real J := by
  classical
  obtain ⟨L,L0,A,A4,τ,τ0,rL,rL0,lower⟩ :=
    canonicalGreenCandidate_cap_lower_with_witness oΩ bΩ ne con ch hR sub κ rep hd
  let α := min 1 τ /16
  have α0 : 0 < α := div_pos (lt_min zero_lt_one τ0) (by norm_num)
  have α1 : α ≤ 1/16 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have ατ : 6*α < τ := by
    have D := div_le_div_of_nonneg_right (min_le_right 1 τ) (by norm_num : (0:ℝ)≤16)
    dsimp [α]
    linarith
  obtain ⟨B,B0,rB,rB0,bound⟩ := canonicalGreenCandidate_separation_bound oΩ bΩ ch hR sub κ rep hd α0
  obtain ⟨C,C0,HC⟩ := canonical_harmonic_local_pole_comparison (d+1)
  let η := min θ τ
  have η0 : 0 < η := lt_min θ0 τ0
  obtain ⟨N,N0,rN,rN0,compare⟩ :=
    canonical_rigid_comparable_interior_poles oΩ bΩ ch hR sub κ rep η0
  let r₀ := min rL (min rB rN)
  let K := N*L*B*C
  refine ⟨K,by dsimp [K]; positivity,A,A4,r₀,lt_min rL0 (lt_min rB0 rN0),?_⟩
  intro y hy r hr z zy zd p py J Jm
  have r1 := hr.2.trans_le (min_le_left rL (min rB rN))
  have r2 := hr.2.trans_le ((min_le_right rL (min rB rN)).trans (min_le_left rB rN))
  have r3 := hr.2.trans_le ((min_le_right rL (min rB rN)).trans (min_le_right rB rN))
  obtain ⟨a,ay,ad,Lo⟩ := lower y hy r ⟨hr.1,r1⟩
  let s := α*r
  have s0 : 0 < s := mul_pos α0 hr.1
  have pa : s < dist (p:E) a := by
    have h1 := mul_le_mul_of_nonneg_right α1 hr.1.le
    have h2 := mul_pos (sub_pos.mpr A4) hr.1
    dsimp [s]
    nlinarith only [dist_triangle (p:E) (a:E) y,ay,py,h1,h2,hr.1]
  let S := (Subtype.val : frontier Ω → E) ⁻¹' J
  have Sm : MeasurableSet S := measurable_subtype_coe Jm
  let f : frontier Ω → ℝ := S.indicator 1
  let u := harmonicBorelExtension κ f
  have fm : Measurable f := measurable_const.indicator Sm
  have fb (x : frontier Ω) : ‖f x‖ ≤ 1 := by by_cases h : x ∈ S <;> simp [f,h]
  have us : ContDiffOn ℝ ∞ u Ω :=
    harmonicBorelExtension_smooth oΩ hR sub (Nat.succ_pos d) κ rep fm zero_le_one fb
  have uh : HarmonicOnNhd u Ω :=
    harmonicBorelExtension_harmonicOnNhd oΩ hR sub (Nat.succ_pos d) κ rep fm zero_le_one fb
  have ue (x : Ω) : u x = (κ x).real S := by
    change (dite ((x:E) ∈ Ω) (fun h ↦ ∫ z, f z ∂κ ⟨x,h⟩) _) = _
    rw [dif_pos x.property]
    exact integral_indicator_one Sm
  have ua (x : Ω) : u x = (ambientHarmonicFiber κ x).real J :=
    (ue x).trans (ambientHarmonicFiber.real_map_subtype κ x Jm).symm
  have u0 (x : E) (hx : x ∈ Ω) : 0 ≤ u x := by
    rw [show u x = (κ ⟨x,hx⟩).real S from ue ⟨x,hx⟩]
    exact measureReal_nonneg
  have M0 : 0 ≤ B*r^(2-((d+1:ℕ):ℝ))*C :=
    mul_nonneg (mul_nonneg B0.le (Real.rpow_nonneg hr.1.le _)) C0.le
  have sph (x : E) (hx : x ∈ Ω) (xs : dist x (a:E) = s) :
      u a*canonicalGreenCandidate oΩ κ a x ≤ (B*r^(2-((d+1:ℕ):ℝ))*C)*u x := by
    let w : Ω := ⟨x,hx⟩
    have ballΩ : closedBall (w:E) (5*s) ⊆ Ω := by
      intro q hq
      by_contra h
      have near : dist q (a:E) ≤ 6*s :=
        (dist_triangle q x (a:E)).trans (by linarith [show dist q x ≤ 5*s from hq])
      have far := ad.trans (infDist_le_dist_of_mem (x:=(a:E)) (show q ∈ Ωᶜ from h))
      have lt := mul_lt_mul_of_pos_right ατ hr.1
      dsimp [s] at near
      linarith [dist_comm q (a:E)]
    have H : u a ≤ C*u x := by
      have H := HC oΩ hR sub (Nat.succ_pos d) κ rep a w s s0
        (by change dist (a:E) x ≤ s; rw [dist_comm]; exact xs.le) ballΩ S Sm
      rw [ue a,show u x = (κ w).real S from ue w]
      exact H
    have V : canonicalGreenCandidate oΩ κ a x ≤ B*r^(2-((d+1:ℕ):ℝ)) :=
      bound y hy r ⟨hr.1,r2⟩ a w ay xs.ge
    calc
      _ ≤ u a*(B*r^(2-((d+1:ℕ):ℝ))) := mul_le_mul_of_nonneg_left V (u0 _ a.property)
      _ ≤ (C*u x)*(B*r^(2-((d+1:ℕ):ℝ))) :=
        mul_le_mul_of_nonneg_right H (mul_nonneg B0.le (Real.rpow_nonneg hr.1.le _))
      _ = _ := by ring
  have green := canonicalGreenCandidate_compare_outside_interior_sphere oΩ bΩ ch hR sub κ rep
    a s0 (u0 _ a.property) M0 us uh u0 sph p pa
  have near : u z ≤ N*u a := by
    rw [ue z,ue a]
    exact compare y hy r ⟨hr.1,r3⟩ z a
      (zy.trans (by linarith [hr.1])) (ay.trans (by linarith [hr.1]))
      ((mul_le_mul_of_nonneg_right (min_le_left θ τ) hr.1.le).trans zd)
      ((mul_le_mul_of_nonneg_right (min_le_right θ τ) hr.1.le).trans ad) S Sm
  let m := (ambientHarmonicFiber κ p).real (closedBall y r)
  let k := d+1-2
  let q := 2-((d+1:ℕ):ℝ)
  have cancel : r^k*r^q = 1 := by
    dsimp [k,q]
    rw [← Real.rpow_natCast r (d+1-2),← Real.rpow_add hr.1,Nat.cast_sub hd]
    rw [show ((d+1:ℕ):ℝ)-((2:ℕ):ℝ)+(2-((d+1:ℕ):ℝ))=0 by push_cast; ring,Real.rpow_zero]
  rw [← ua z,← ua p]
  change u z*m ≤ K*u p
  calc
    _ ≤ (N*u a)*m := mul_le_mul_of_nonneg_right near measureReal_nonneg
    _ ≤ (N*u a)*((L*r^k)*canonicalGreenCandidate oΩ κ p a) :=
      mul_le_mul_of_nonneg_left (Lo p py) (mul_nonneg N0.le (u0 _ a.property))
    _ = (N*L*r^k)*(u a * canonicalGreenCandidate oΩ κ a p) := by
      rw [canonicalGreenCandidate_symmetric oΩ hR sub κ rep hd p a]
      ring
    _ ≤ (N*L*r^k)*((B*r^q*C)*u p) :=
      mul_le_mul_of_nonneg_left green (mul_nonneg (mul_nonneg N0.le L0.le) (pow_nonneg hr.1.le _))
    _ = K*u p := by
      calc
        _ = (N*L*B*C)*(r^k*r^q)*u p := by ring
        _ = _ := by rw [cancel,mul_one]

theorem canonical_rigid_corkscrew_fixed_pole_upper_comparison {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty)
    (con : IsPreconnected Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) :
    CorkscrewFixedPoleUpperComparison κ p := by
  intro θ θ0
  obtain ⟨H,H0,A,A4,r₀,r0,compare⟩ :=
    canonical_rigid_corkscrew_product_upper_far oΩ bΩ ne con ch hR sub κ rep hd θ0
  obtain ⟨δ,δ0,d⟩ := isOpen_iff.mp oΩ (p:E) p.property
  have A0 : 0 < A := by linarith
  refine ⟨H,H0,min r₀ (δ/A),lt_min r0 (div_pos δ0 A0),?_⟩
  intro y hy r hr z zy zd J Jm _
  have out : y ∉ Ω := (oΩ.frontier_eq.le hy).2
  have Y : δ ≤ dist (p:E) y := by
    by_contra! h
    exact out (d (show dist y (p:E) < δ from (dist_comm y (p:E)).trans_lt h))
  have far : A*r < dist (p:E) y := by
    have T := (lt_div_iff₀ A0).mp (hr.2.trans_le (min_le_right _ _))
    linarith [T,Y,mul_comm A r]
  have pos := canonical_rigid_surface_cap_mass_pos oΩ bΩ con ch hR sub κ rep p hy hr.1
  rw [← mul_div_assoc]
  apply (le_div_iff₀ pos).mpr
  exact compare y hy r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ z zy zd p far J Jm

#print axioms canonical_rigid_corkscrew_product_upper_far
#print axioms canonical_rigid_corkscrew_fixed_pole_upper_comparison
end
end WassersteinHarmonicMapUniqueness
