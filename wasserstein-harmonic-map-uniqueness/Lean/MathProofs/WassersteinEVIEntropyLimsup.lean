import MathProofs.WassersteinNonlocalLimsup
import MathProofs.WassersteinLipschitzNonlocalScalar

/-! The full renormalized scalar cross term and the entropy weak derivative
are obtained using only finiteness of the old metric limsup energy. -/
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

theorem lmtv_weak_evi_limsup_realizes_entropy_gradient
    {Y : Type*} [MetricSpace Y] {Ω : Set E} (hΩ : IsOpen Ω) (hV : ℒ Ω < ∞)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {Ent : Y → ℝ} {S : ℝ → Y → Y}
    (evi : IntegratedEVI (fun x y ↦ dist x y ^ 2) Ent S)
    (hE : LowerSemicontinuous Ent)
    (dec : ∀ x : Y, AntitoneOn (fun t ↦ Ent (S t x)) (Ici 0))
    (contr : ∀ r ≥ (0:ℝ), ∀ x y, dist (S r x) (S r y) ≤ dist x y)
    (semigroup : ∀ r s, 0 ≤ r → 0 ≤ s → ∀ x, S (r+s) x = S r (S s x))
    {M : ℝ} (M₀ : 0 ≤ M) (osc : ∀ x y, Ent x-Ent y ≤ M)
    {w : E → Y} {δ : ℝ} (δ₀ : 0 < δ) {φ : E → ℝ} (hnφ : ∀ x ∈ Ω, 0 ≤ φ x)
    (v : E → Y) (hv : ∀ x ∈ Ω, v x = S (δ+φ x) (w x))
    (b : E → ℝ) (hb : ∀ x ∈ Ω, b x = Ent (v x))
    (cw : Measurable (fun p : E × E ↦ dist (w p.1) (w p.2)^2))
    (cv : Measurable (fun p : E × E ↦ dist (v p.1) (v p.2)^2))
    {C N P : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) (hP : 0 ≤ P)
    (bw : ∀ x ∈ Ω, ∀ y ∈ Ω, dist (w x) (w y)^2 ≤ C)
    (bv : ∀ x ∈ Ω, ∀ y ∈ Ω, dist (v x) (v y)^2 ≤ C)
    (bφ : ∀ x ∈ Ω, ‖φ x‖ ≤ P) (bB : ∀ x ∈ Ω, ‖b x‖ ≤ N)
    (hφ : Measurable φ) (hB : Measurable b) (mφ : MemLp φ 2 ℒ) (mb : MemLp b 2 ℒ)
    {G : E → E} (mG : MemLp G 2 ℒ)
    (af : ∀ z : E, weakDirectionalDerivative ℒ Ω z φ (directionGrad G z))
    (hOld : (𝓝[>] (0:ℝ)).IsBoundedUnder (· ≤ ·)
      (fun t ↦ lmtvDirApprox Ω t (fun x y ↦ dist (w x) (w y)^2))) :
    ∃ H : E → E, MemLp H 2 ℒ ∧
      (∀ z : E, weakDirectionalDerivative ℒ Ω z b (directionGrad H z)) ∧
      (𝓝[>] (0:ℝ)).IsBoundedUnder (· ≤ ·)
        (fun t ↦ lmtvDirApprox Ω t (fun x y ↦ dist (v x) (v y)^2)) ∧
      limsup (fun t ↦ lmtvDirApprox Ω t (fun x y ↦ dist (v x) (v y)^2)) (𝓝[>] 0) +
        (∫ x in Ω, inner ℝ (G x) (H x)) ≤
      limsup (fun t ↦ lmtvDirApprox Ω t (fun x y ↦ dist (w x) (w y)^2)) (𝓝[>] 0) := by
  let k := √(4*M/δ)
  have kp : 0 ≤ k := Real.sqrt_nonneg _
  have sh (x : E) (hx : x ∈ Ω) (y : E) (hy : y ∈ Ω) :
      dist (v x) (v y) ≤ dist (w x) (w y)+k*|φ x-φ y| := by
    simpa only [hv x hx,hv y hy,k] using
      (bounded_evi_shifted_estimates evi hE dec contr semigroup M₀ osc δ₀
        (w x) (w y) (φ x) (φ y) (hnφ x hx) (hnφ y hy)).1
  obtain ⟨B, hBO⟩ := hOld.eventually_le
  let P₀ := ∫ x in Ω, inner ℝ (G x) (G x)
  have T := lmtv_scalar_limit_of_lipschitz_weak hΩ bΩ ch mφ mφ mG mG af af
  have pφ : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), lmtvScalarApprox Ω t φ φ ≤ max P₀ 0+1 :=
    (T.eventually (gt_mem_nhds (by linarith [le_max_left P₀ 0] : P₀ < max P₀ 0+1))).mono
      (fun _ h ↦ h.le)
  let J := 2*max B 0+k^2*(max P₀ 0+1)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have bound : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), lmtvDirApprox Ω t
      (fun x y ↦ dist (v x) (v y)^2) ≤ J := by
    filter_upwards [self_mem_nhdsWithin,hBO,pφ] with t ht bo bp
    refine (lmtv_shifted_metric_pair_bound (Nat.succ_pos d) hΩ hV kp sh cw cv hφ hC hP bw bv bφ ht).trans ?_
    have a := mul_le_mul_of_nonneg_left (bo.trans (le_max_left B 0)) (by norm_num : (0:ℝ) ≤ 2)
    have b := mul_le_mul_of_nonneg_left bp (sq_nonneg k)
    exact add_le_add a b
  obtain ⟨H, mH, ag⟩ := entropy_energy_realizes_weak_gradient_of_eventually_bounded
    (Nat.succ_pos d) hΩ hV evi hE dec contr semigroup M₀ osc δ₀ hnφ v hv b hb hB mb hN hC bB cv bv hJ bound
  refine ⟨H,mH,ag,isBoundedUnder_of_eventually_le bound,?_⟩
  refine limsup_sub_of_tendsto hOld ?_
    (lmtv_scalar_limit_of_lipschitz_weak hΩ bΩ ch mφ mb mG mH af ag) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact lmtvDirApprox_nonneg (Nat.succ_pos d) Ω ht (fun _ _ ↦ sq_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have sy (x y : Y) : dist x y ^ 2 = dist y x ^ 2 := by rw [dist_comm]
    have co (x y : Y) (r : ℝ) (hr : 0 ≤ r) : dist (S r x) (S r y)^2 ≤ dist x y ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (contr r hr x y) 2
    have no (x : E) (hx : x ∈ Ω) : 0 ≤ δ+φ x := add_nonneg δ₀.le (hnφ x hx)
    have bwn (x : E) (hx : x ∈ Ω) (y : E) (hy : y ∈ Ω) : ‖dist (w x) (w y)^2‖ ≤ C := by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact bw x hx y hy
    have bvn (x : E) (hx : x ∈ Ω) (y : E) (hy : y ∈ Ω) : ‖dist (v x) (v y)^2‖ ≤ C := by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact bv x hx y hy
    exact lmtv_nonlocal_evi_measurable (Nat.succ_pos d) hΩ hV sy evi co dec no
      v hv b hb cw cv hC hP hN bwn bvn bφ bB hφ hB ht

#print axioms lmtv_weak_evi_limsup_realizes_entropy_gradient
end
end WassersteinHarmonicMapUniqueness
