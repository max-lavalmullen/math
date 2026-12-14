import MathProofs.WassersteinL2Multiplier

/-! Joint strong L² convergence when the uniformly bounded coefficients
converge pointwise almost everywhere and the vector fields converge strongly. -/
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure X}
local notation "V" => Lp H 2 μ

def w_l2_smul (c : X → ℝ) (g : V) {C : ℝ}
    (mc : AEStronglyMeasurable c μ) (hC : ∀ᵐ x ∂μ, ‖c x‖ ≤ C) : V :=
  (w_l2_smul_mem mc (Lp.memLp g) hC).toLp (fun x ↦ c x • g x)

theorem w_l2_smul_ae (c : X → ℝ) (g : V) {C : ℝ}
    (mc : AEStronglyMeasurable c μ) (hC : ∀ᵐ x ∂μ, ‖c x‖ ≤ C) :
    ⇑(w_l2_smul c g mc hC) =ᶠ[ae μ] (fun x ↦ c x • g x) :=
  (w_l2_smul_mem mc (Lp.memLp g) hC).coeFn_toLp

theorem w_l2_smul_tendsto {c : ℕ → X → ℝ} {b : X → ℝ} {C : ℝ}
    {g : ℕ → V} {h : V} (hC : 0 ≤ C)
    (mc : ∀ n, AEStronglyMeasurable (c n) μ) (mb : AEStronglyMeasurable b μ)
    (bc : ∀ n, ∀ᵐ x ∂μ, ‖c n x‖ ≤ C) (bb : ∀ᵐ x ∂μ, ‖b x‖ ≤ C)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ c n x) atTop (𝓝 (b x)))
    (gh : Tendsto g atTop (𝓝 h)) :
    Tendsto (fun n ↦ w_l2_smul (c n) (g n) (mc n) (bc n)) atTop
      (𝓝 (w_l2_smul b h mb bb)) := by
  let bdiff (n : ℕ) (x : X) := c n x - b x
  have bbd (n : ℕ) : ∀ᵐ x ∂μ, ‖bdiff n x‖ ≤ 2 * C := by
    filter_upwards [bc n, bb] with x h₁ h₂
    exact (norm_sub_le _ _).trans (by linarith)
  have mbd (n : ℕ) : AEStronglyMeasurable (bdiff n) μ := (mc n).sub mb
  let e (n : ℕ) := w_l2_smul (c n) (g n - h) (mc n) (bc n)
  let f (n : ℕ) := w_l2_smul (bdiff n) h (mbd n) (bbd n)
  have ef (n : ℕ) :
      w_l2_smul (c n) (g n) (mc n) (bc n) =
      e n + f n + w_l2_smul b h mb bb := by
    apply Lp.ext
    filter_upwards [w_l2_smul_ae (c n) (g n) (mc n) (bc n),
      Lp.coeFn_add (e n + f n) (w_l2_smul b h mb bb), Lp.coeFn_add (e n) (f n),
      w_l2_smul_ae (c n) (g n-h) (mc n) (bc n),
      w_l2_smul_ae (bdiff n) h (mbd n) (bbd n), w_l2_smul_ae b h mb bb,
      Lp.coeFn_sub (g n) h] with x q r s t u v y
    dsimp at q r s t u v y ⊢
    change e n x = _ at t
    change f n x = _ at u
    rw [q, r, s, t, u, v, y]
    simp [bdiff, smul_sub, sub_smul]
  have eg : Tendsto e atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ghn := ((gh.sub (tendsto_const_nhds (x := h))).norm)
    rw [sub_self, norm_zero] at ghn
    have up := (tendsto_const_nhds (x := C)).mul ghn
    simp only [mul_zero] at up
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up (fun n ↦ norm_nonneg _)
    intro n
    simpa only [e, w_l2_smul, Lp.toLp_coeFn] using
      w_l2_smul_norm_bound hC (mc n) (Lp.memLp (g n-h)) (bc n)
  have fg : Tendsto f atTop (𝓝 0) := by
    apply w_l2_smul_tendsto_zero mbd (Lp.memLp h) bbd
    filter_upwards [lim] with x hx
    simpa [bdiff] using hx.sub (tendsto_const_nhds (x := b x))
  have heq : (fun n ↦ w_l2_smul (c n) (g n) (mc n) (bc n)) =
      (fun n ↦ e n + f n + w_l2_smul b h mb bb) := funext ef
  rw [heq]
  simpa using (eg.add fg).add (tendsto_const_nhds (x := w_l2_smul b h mb bb))

#print axioms w_l2_smul_tendsto
end
end WassersteinHarmonicMapUniqueness
