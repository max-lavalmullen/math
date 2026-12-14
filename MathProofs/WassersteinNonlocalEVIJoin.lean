import MathProofs.WassersteinScalarNonlocal
import MathProofs.WassersteinEVIDifferenceQuotient

/-! Section 5 weak EVI inequality. The actual scalar limit is internal;
existence of the flow and convergence of the metric approximations are
explicit remaining hypotheses. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

def lmtvPair (Ω : Set E) (t : ℝ) (A : E → E → ℝ) : ℝ :=
  ∫ x in Ω, ∫ y in Ω ∩ Metric.closedBall x t, A x y

def LmtvPairIntegrable (Ω : Set E) (t : ℝ) (A : E → E → ℝ) : Prop :=
  (∀ x ∈ Ω, IntegrableOn (A x) (Ω ∩ Metric.closedBall x t) ℒ) ∧
  IntegrableOn (fun x ↦ ∫ y in Ω ∩ Metric.closedBall x t, A x y) Ω ℒ

theorem lmtv_pair_inequality {Ω : Set E} (hΩ : MeasurableSet Ω) (t : ℝ)
    {A B C : E → E → ℝ}
    (iA : LmtvPairIntegrable Ω t A) (iB : LmtvPairIntegrable Ω t B) (iC : LmtvPairIntegrable Ω t C)
    (H : ∀ x ∈ Ω, ∀ y ∈ Ω, A x y + B x y ≤ C x y) :
    lmtvPair Ω t A + lmtvPair Ω t B ≤ lmtvPair Ω t C := by
  unfold lmtvPair
  rw [← integral_add iA.2 iB.2]
  apply integral_mono_ae (iA.2.add iB.2) iC.2
  filter_upwards [ae_restrict_mem (μ := ℒ) hΩ] with x hx
  change (∫ y in Ω ∩ Metric.closedBall x t, A x y) +
    (∫ y in Ω ∩ Metric.closedBall x t, B x y) ≤ ∫ y in Ω ∩ Metric.closedBall x t, C x y
  rw [← integral_add (iA.1 x hx) (iB.1 x hx)]
  apply integral_mono_ae ((iA.1 x hx).add (iB.1 x hx)) (iC.1 x hx)
  filter_upwards [ae_restrict_mem (μ := ℒ) (hΩ.inter Metric.isClosed_closedBall.measurableSet)] with y hy
  exact H x hx y hy.1

theorem lmtv_pair_cost_half (Ω : Set E) (t : ℝ) (A : E → E → ℝ) :
    lmtvPair Ω t (fun x y ↦ A x y / 2) = lmtvPair Ω t A / 2 := by
  simp only [lmtvPair, integral_div]

theorem lmtv_nonlocal_evi {X : Type*} (hd : 0 < d) {Ω : Set E} (hΩ : IsOpen Ω)
    {cost : X → X → ℝ} (symm : ∀ x y, cost x y = cost y x) {Ent : X → ℝ} {S : ℝ → X → X}
    (h : IntegratedEVI cost Ent S)
    (contr : ∀ x y : X, ∀ r ≥ 0, cost (S r x) (S r y) ≤ cost x y)
    (dec : ∀ x : X, AntitoneOn (fun t ↦ Ent (S t x)) (Ici 0))
    {w : E → X} {δ : ℝ} {φ : E → ℝ} (hδ : ∀ x ∈ Ω, 0 ≤ δ+φ x)
    (v : E → X) (hv : ∀ x ∈ Ω, v x = S (δ+φ x) (w x))
    (b : E → ℝ) (hb : ∀ x ∈ Ω, b x = Ent (v x))
    {t : ℝ} (ht : 0 < t)
    (iNew : LmtvPairIntegrable Ω t (fun x y ↦ cost (v x) (v y)/2))
    (iOld : LmtvPairIntegrable Ω t (fun x y ↦ cost (w x) (w y)/2))
    (iCross : LmtvPairIntegrable Ω t (fun x y ↦ (φ y-φ x)*(b y-b x))) :
    lmtvDirApprox Ω t (fun x y ↦ cost (v x) (v y)) + lmtvScalarApprox Ω t φ b ≤
      lmtvDirApprox Ω t (fun x y ↦ cost (w x) (w y)) := by
  have J := lmtv_pair_inequality hΩ.measurableSet t iNew iCross iOld (fun x hx y hy ↦ by
    have h' := integrated_evi_two_point_shift symm h contr dec (w x) (w y) (hδ x hx) (hδ y hy)
    rw [← hv x hx, ← hv y hy, ← hb x hx, ← hb y hy] at h'
    have k : (φ y-φ x)*(b y-b x) = (φ x-φ y)*(b x-b y) := by ring
    rw [k]
    exact h')
  have hn : 0 < lmtvCd d * t^(d+2) := mul_pos (lmtvCd_pos hd) (pow_pos ht _)
  have M := div_le_div_of_nonneg_right J hn.le
  rw [add_div, lmtv_pair_cost_half, lmtv_pair_cost_half, div_div, div_div] at M
  simpa only [lmtvDirApprox, lmtvScalarApprox, lmtvPair, ← mul_assoc] using M

theorem lmtv_weak_evi_of_limit
    {X : Type*} (hd : 0 < d) {Ω : Set E} (hΩ : IsOpen Ω)
    {cost : X → X → ℝ} (symm : ∀ x y, cost x y = cost y x) {Ent : X → ℝ} {S : ℝ → X → X}
    (h : IntegratedEVI cost Ent S)
    (contr : ∀ x y : X, ∀ r ≥ 0, cost (S r x) (S r y) ≤ cost x y)
    (dec : ∀ x : X, AntitoneOn (fun t ↦ Ent (S t x)) (Ici 0))
    {w : E → X} {δ : ℝ} {φ : E → ℝ} (hδ : ∀ x ∈ Ω, 0 ≤ δ+φ x)
    (v : E → X) (hv : ∀ x ∈ Ω, v x = S (δ+φ x) (w x))
    (b : E → ℝ) (hb : ∀ x ∈ Ω, b x = Ent (v x))
    (hφ : Measurable φ) (hB : Measurable b) (mφ : MemLp φ 2 ℒ) (mb : MemLp b 2 ℒ)
    {G H : E → E} (hG : Measurable G) (hH : Measurable H)
    (GI : Integrable (fun x ↦ ‖G x‖^2) ℒ) (HI : Integrable (fun x ↦ ‖H x‖^2) ℒ)
    (af : ∀ z ∈ sourceBall d, scalarDirectionGraph φ G mφ hG GI z)
    (ag : ∀ z ∈ sourceBall d, scalarDirectionGraph b H mb hH HI z)
    {En Ew : ℝ}
    (hNew : Tendsto (fun t ↦ lmtvDirApprox Ω t (fun x y ↦ cost (v x) (v y))) (𝓝[>] 0) (𝓝 En))
    (hOld : Tendsto (fun t ↦ lmtvDirApprox Ω t (fun x y ↦ cost (w x) (w y))) (𝓝[>] 0) (𝓝 Ew))
    (int : ∀ᶠ t : ℝ in 𝓝[>] 0,
      LmtvPairIntegrable Ω t (fun x y ↦ cost (v x) (v y)/2) ∧
      LmtvPairIntegrable Ω t (fun x y ↦ cost (w x) (w y)/2) ∧
      LmtvPairIntegrable Ω t (fun x y ↦ (φ y-φ x)*(b y-b x))) :
    En + (∫ x in Ω, inner ℝ (G x) (H x)) ≤ Ew := by
  refine evi_difference_quotient_limit hNew
    (lmtv_scalar_nonlocal_limit hd hΩ hφ hB mφ mb hG hH GI HI af ag) hOld ?_
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [ht, int] with t ht hi
  exact lmtv_nonlocal_evi hd hΩ symm h contr dec hδ v hv b hb ht hi.1 hi.2.1 hi.2.2

#print axioms lmtv_nonlocal_evi
#print axioms lmtv_weak_evi_of_limit
end
end WassersteinHarmonicMapUniqueness
