import MathProofs.WassersteinShiftedEnergyBound
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! Real limsup comparison for the actual metric nonlocal energies. No
metric approximant convergence is needed once the old energy is finite. -/
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem limsup_sub_of_tendsto {I : Type*} {F : Filter I} [F.NeBot]
    {n o s : I → ℝ} {L : ℝ} (ho : F.IsBoundedUnder (· ≤ ·) o)
    (hn : ∀ᶠ t in F, 0 ≤ n t) (hs : Tendsto s F (𝓝 L))
    (h : ∀ᶠ t in F, n t + s t ≤ o t) :
    limsup n F + L ≤ limsup o F := by
  have hN : F.IsCoboundedUnder (· ≤ ·) n := isCoboundedUnder_le_of_eventually_le F hn
  by_contra! bad
  let ε := (limsup n F + L - limsup o F)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have U := eventually_lt_of_limsup_lt (show limsup o F < limsup o F+ε/2 by linarith) ho
  have D := hs.eventually (lt_mem_nhds (show L-ε/2 < L by linarith))
  have b : ∀ᶠ t in F, n t ≤ limsup o F - L + ε := by
    filter_upwards [U,D,h] with t ut dt ht
    linarith
  have J := limsup_le_of_le hN b
  dsimp [ε] at J
  linarith

theorem lmtv_nonlocal_evi_measurable
    {X : Type*} (hd : 0 < d) {Ω : Set E} (hΩ : IsOpen Ω) (hV : ℒ Ω < ∞)
    {cost : X → X → ℝ} (symm : ∀ x y, cost x y = cost y x) {Ent : X → ℝ} {S : ℝ → X → X}
    (h : IntegratedEVI cost Ent S)
    (contr : ∀ x y : X, ∀ r ≥ 0, cost (S r x) (S r y) ≤ cost x y)
    (dec : ∀ x : X, AntitoneOn (fun t ↦ Ent (S t x)) (Ici 0))
    {w : E → X} {δ : ℝ} {φ : E → ℝ} (hδ : ∀ x ∈ Ω, 0 ≤ δ+φ x)
    (v : E → X) (hv : ∀ x ∈ Ω, v x = S (δ+φ x) (w x))
    (b : E → ℝ) (hb : ∀ x ∈ Ω, b x = Ent (v x))
    (cw : Measurable (fun p : E × E ↦ cost (w p.1) (w p.2)))
    (cv : Measurable (fun p : E × E ↦ cost (v p.1) (v p.2)))
    {C M N : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (bw : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖cost (w x) (w y)‖ ≤ C)
    (bv : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖cost (v x) (v y)‖ ≤ C)
    (bφ : ∀ x ∈ Ω, ‖φ x‖ ≤ M) (bB : ∀ x ∈ Ω, ‖b x‖ ≤ N)
    (hφ : Measurable φ) (hB : Measurable b) {t : ℝ} (ht : 0 < t) :
    lmtvDirApprox Ω t (fun x y ↦ cost (v x) (v y)) + lmtvScalarApprox Ω t φ b ≤
      lmtvDirApprox Ω t (fun x y ↦ cost (w x) (w y)) := by
  have B (a : E → X) (ha : Measurable (fun p : E × E ↦ cost (a p.1) (a p.2)))
      (ba : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖cost (a x) (a y)‖ ≤ C) :
      LmtvPairIntegrable Ω t (fun x y ↦ cost (a x) (a y)/2) := by
    refine lmtvPairIntegrable_of_bounded_measurable hΩ.measurableSet hV t (ha.div_const 2)
      (C := C/2) (by positivity) ?_
    intro x hx y hy
    rw [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (ba x hx y hy) (by norm_num)
  apply lmtv_nonlocal_evi hd hΩ symm h contr dec hδ v hv b hb ht
  · exact B v cv bv
  · exact B w cw bw
  · have hm : Measurable (fun p : E × E ↦ (φ p.2-φ p.1)*(b p.2-b p.1)) :=
      ((hφ.comp measurable_snd).sub (hφ.comp measurable_fst)).mul
        ((hB.comp measurable_snd).sub (hB.comp measurable_fst))
    refine lmtvPairIntegrable_of_bounded_measurable hΩ.measurableSet hV t hm
      (C := (2*M)*(2*N)) (by positivity) ?_
    intro x hx y hy
    have h₁ : ‖φ y-φ x‖ ≤ 2*M :=
      (norm_sub_le _ _).trans (by linarith [bφ x hx, bφ y hy])
    have h₂ : ‖b y-b x‖ ≤ 2*N :=
      (norm_sub_le _ _).trans (by linarith [bB x hx, bB y hy])
    rw [norm_mul]
    exact mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)

#print axioms limsup_sub_of_tendsto
#print axioms lmtv_nonlocal_evi_measurable
end
end WassersteinHarmonicMapUniqueness
