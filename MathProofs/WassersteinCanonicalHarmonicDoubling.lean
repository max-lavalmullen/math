import MathProofs.WassersteinDepthWitnessGreenLower
import MathProofs.WassersteinGreenUpperAllDimensions
import MathProofs.WassersteinLocalizedPositiveGreen

/-! Same-scale doubling at a far pole is a consequence of the
two-extent Green estimates and comparison between two genuinely
interior corkscrews. No boundary Harnack or density is used. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem cap_doubling_scale_cancellation {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    (2*r)^(n-2)*(r/32)^(2-(n:ℝ)) = (64:ℝ)^(n-2) := by
  have he : 2-(n:ℝ) = -((n-2:ℕ):ℝ) := by
    rw [Nat.cast_sub hn]
    norm_num
  rw [he,Real.rpow_neg (by positivity : 0 ≤ r/32),Real.rpow_natCast,
    ← div_eq_mul_inv,← div_pow]
  congr 1
  field_simp [hr.ne']
  <;> ring

set_option maxHeartbeats 2100000 in
theorem canonical_rigid_harmonic_closed_cap_doubling_far {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty) (con : IsPreconnected Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) :
    ∃ K > (0:ℝ), ∃ A > (1:ℝ), ∃ r₀ > (0:ℝ),
      ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀, ∀ p : Ω,
        A*r < dist (p:E) y →
          (ambientHarmonicFiber κ p).real (closedBall y (2*r)) ≤
            K*(ambientHarmonicFiber κ p).real (closedBall y r) := by
  obtain ⟨L,L0,F,F4,θ,θ0,rL,rL0,lower⟩ :=
    canonicalGreenCandidate_cap_lower_with_witness oΩ bΩ ne con ch hR sub κ rep hd
  obtain ⟨U,U0,rU,rU0,upper⟩ :=
    canonicalGreenCandidate_cap_upper_all_dimensions oΩ bΩ ch hR sub κ rep hd
  obtain ⟨σ,σ0,rS,rS0,geo⟩ := bounded_rigid_uniform_interior_corkscrew oΩ bΩ ch
  let η := min θ (σ/64)
  have η0 : 0 < η := lt_min θ0 (by positivity)
  obtain ⟨N,N0,B,B1,rH,rH0,compare⟩ := bounded_rigid_localized_harnack_step oΩ bΩ ch η0
  let A := max (2*B) (2*F)
  have A1 : 1 < A := (show 1 < 2*B by linarith).trans_le (le_max_left _ _)
  let K := L*N*U*(64:ℝ)^(d+1-2)
  let t := min (min rL rU) (min rS rH)/2
  have tp : 0 < t := half_pos (lt_min (lt_min rL0 rU0) (lt_min rS0 rH0))
  refine ⟨K,by dsimp [K]; positivity,A,A1,t,tp,?_⟩
  intro y hy r hr p hp
  have r2 : 0 < 2*r := by linarith [hr.1]
  have rL' : 2*r < rL := by
    have h := (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mp hr.2
    linarith [h.trans_le ((min_le_left _ _).trans (min_le_left rL rU))]
  have rH' : 2*r < rH := by
    have h := (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mp hr.2
    linarith [h.trans_le ((min_le_right _ _).trans (min_le_right rS rH))]
  have rU' : r/32 < rU := by
    have h := (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mp hr.2
    linarith [h.trans_le ((min_le_left _ _).trans (min_le_right rL rU)),hr.1]
  have rS' : r/32 < rS := by
    have h := (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mp hr.2
    linarith [h.trans_le ((min_le_right _ _).trans (min_le_left rS rH)),hr.1]
  have farL : F*(2*r) < dist (p:E) y := by
    have le := mul_le_mul_of_nonneg_right (le_max_right (2*B) (2*F)) hr.1.le
    nlinarith only [le,hp]
  have farH : B*(2*r) < dist (p:E) y := by
    have le := mul_le_mul_of_nonneg_right (le_max_left (2*B) (2*F)) hr.1.le
    nlinarith only [le,hp]
  have farU : r/32 < dist (p:E) y := by
    linarith [mul_pos (sub_pos.mpr A1) hr.1]
  obtain ⟨x,xy,xd,Lo⟩ := lower y hy (2*r) ⟨r2,rL'⟩
  obtain ⟨z,zΩ,zy,zd⟩ := interiorCorkscrew_depth ne σ0 (geo y hy) ⟨div_pos hr.1 (by norm_num),rS'⟩
  let q : Ω := ⟨z,zΩ⟩
  have qClose : dist (q:E) y ≤ (r/32)/2 := by change dist z y ≤ _; linarith [hr.1]
  have qDepth : η*(2*r) ≤ infDist (q:E) Ωᶜ := by
    change _ ≤ infDist z Ωᶜ
    calc
      _ ≤ (σ/64)*(2*r) := mul_le_mul_of_nonneg_right (min_le_right _ _) r2.le
      _ = σ*(r/32) := by ring
      _ ≤ _ := zd
  have xDepth : η*(2*r) ≤ infDist (x:E) Ωᶜ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) r2.le).trans xd
  have Hs : 2*r < B*(2*r) := by
    nlinarith only [mul_pos (sub_pos.mpr B1) r2]
  have xy' : dist (x:E) y ≤ 2*r := by linarith [hr.1]
  have qy' : dist (q:E) y ≤ 2*r := by linarith [hr.1]
  obtain ⟨u,e,mean,iu,nu⟩ := canonicalGreenCandidate_localized_positive_radial_mean oΩ bΩ con ch
    hR sub κ rep hd p y (r2.trans Hs) farH
  have cmp := compare y hy (2*r) ⟨r2,rH'⟩ (x:E) x.property (q:E) q.property
    xy' qy' xDepth qDepth mean iu nu
  have ex := e (show (x:E) ∈ Ω ∩ ball y (B*(2*r)) from ⟨x.property,xy'.trans_lt Hs⟩)
  have eq := e (show (q:E) ∈ Ω ∩ ball y (B*(2*r)) from ⟨q.property,qy'.trans_lt Hs⟩)
  rw [ex,eq] at cmp
  have Up := upper y hy (r/32) ⟨div_pos hr.1 (by norm_num),rU'⟩ p q farU qClose
  rw [show 32*(r/32)=r by ring] at Up
  let m := (ambientHarmonicFiber κ p).real (closedBall y r)
  have sc := cap_doubling_scale_cancellation hd hr.1
  calc
    _ ≤ (L*(2*r)^(d+1-2))*canonicalGreenCandidate oΩ κ p x := Lo p farL
    _ ≤ (L*(2*r)^(d+1-2))*(N*canonicalGreenCandidate oΩ κ p q) :=
      mul_le_mul_of_nonneg_left cmp (by positivity)
    _ ≤ (L*(2*r)^(d+1-2))*(N*(U*(r/32)^(2-((d+1:ℕ):ℝ))*m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Up N0.le) (by positivity)
    _ = K*m := by
      change _ = (L*N*U*(64:ℝ)^(d+1-2))*m
      rw [← sc]
      ring

theorem fixed_pole_closed_cap_doubling {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty) (con : IsPreconnected Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) :
    ∃ K > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      (ambientHarmonicFiber κ p).real (closedBall y (2*r)) ≤
        K*(ambientHarmonicFiber κ p).real (closedBall y r) := by
  obtain ⟨K,K0,A,A1,r₀,r₀0,H⟩ :=
    canonical_rigid_harmonic_closed_cap_doubling_far oΩ bΩ ne con ch hR sub κ rep hd
  obtain ⟨δ,δ0,d⟩ := isOpen_iff.mp oΩ (p:E) p.property
  have A0 := zero_lt_one.trans A1
  refine ⟨K,K0,min r₀ (δ/A),lt_min r₀0 (div_pos δ0 A0),?_⟩
  intro y hy r hr
  have hyout : y ∉ Ω := (oΩ.frontier_eq.le hy).2
  have far : δ ≤ dist (p:E) y := by
    by_contra! h
    exact hyout (d (show dist y (p:E) < δ from (dist_comm y (p:E)).trans_lt h))
  have J := (lt_div_iff₀ A0).mp (hr.2.trans_le (min_le_right _ _))
  exact H y hy r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ p (by linarith [J,far, mul_comm A r])

#print axioms canonical_rigid_harmonic_closed_cap_doubling_far
#print axioms fixed_pole_closed_cap_doubling
end
end WassersteinHarmonicMapUniqueness
