import MathProofs.WassersteinFiniteEnergyWeak
import MathProofs.WassersteinNonlocalIntegrable
import MathProofs.WassersteinBoundedEVIShift

/-! Connect the actual scalar quotient to the paper's normalized metric
energy, then apply the uniform positive-time entropy bound. -/
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem movingDQ_energy_eq {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : Measurable f) (mf : MemLp f 2 ℒ) {t : ℝ} (ht : 0 < t) :
    (∫ p, movingDQ Ω f t p ^ 2 ∂(ballDirections d).prod ℒ) / lmtvCd d =
      lmtvScalarApprox Ω t f f := by
  rw [lmtv_scalar_rescale hΩ hf hf mf mf ht, integral_prod]
  · congr 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases h : x ∈ scalarPairDomain Ω t z <;> simp [movingDQ,h,pow_two]
  · exact (memLp_two_iff_integrable_sq (movingDQ_memLp hΩ hf mf t).1).1
      (movingDQ_memLp hΩ hf mf t)

theorem entropy_energy_realizes_weak_gradient_of_eventually_bounded {Y : Type*} [MetricSpace Y]
    (hd : 0 < d) {Ω : Set E} (hΩ : IsOpen Ω) (hΩV : ℒ Ω < ∞)
    {S : ℝ → Y → Y} {Ent : Y → ℝ}
    (evi : IntegratedEVI (fun x y ↦ dist x y ^ 2) Ent S)
    (hE : LowerSemicontinuous Ent)
    (dec : ∀ x : Y, AntitoneOn (fun t ↦ Ent (S t x)) (Ici 0))
    (contr : ∀ r ≥ (0:ℝ), ∀ x y, dist (S r x) (S r y) ≤ dist x y)
    (semigroup : ∀ r s, 0 ≤ r → 0 ≤ s → ∀ x, S (r+s) x = S r (S s x))
    {M : ℝ} (M₀ : 0 ≤ M) (osc : ∀ x y, Ent x-Ent y ≤ M)
    {δ : ℝ} (δ₀ : 0 < δ) {w : E → Y} {φ : E → ℝ} (hφ : ∀ x ∈ Ω, 0 ≤ φ x)
    (v : E → Y) (hv : ∀ x ∈ Ω, v x = S (δ+φ x) (w x))
    (b : E → ℝ) (hb : ∀ x ∈ Ω, b x = Ent (v x))
    (hbM : Measurable b) (mb : MemLp b 2 ℒ)
    {N C : ℝ} (hN : 0 ≤ N) (hC : 0 ≤ C)
    (bb : ∀ x ∈ Ω, ‖b x‖ ≤ N)
    (cv : Measurable (fun p : E × E ↦ dist (v p.1) (v p.2)^2))
    (bv : ∀ x ∈ Ω, ∀ y ∈ Ω, dist (v x) (v y)^2 ≤ C)
    {B : ℝ} (hB : 0 ≤ B)
    (hNew : ∀ᶠ t : ℝ in 𝓝[>] 0,
      lmtvDirApprox Ω t (fun x y ↦ dist (v x) (v y)^2) ≤ B) :
    ∃ G : E → E, MemLp G 2 ℒ ∧
      ∀ z : E, weakDirectionalDerivative ℒ Ω z b (directionGrad G z) := by
  let k := √(4*M/δ)
  let A := 2*k^2 * B
  apply nonlocal_energy_realizes_weak_gradient hd hΩ hbM mb (A := A) (by dsimp [A]; positivity)
  filter_upwards [self_mem_nhdsWithin, hNew] with t (ht : 0 < t) te
  let F : E → E → ℝ := fun x y ↦ (b y-b x)*(b y-b x)
  let H : E → E → ℝ := fun x y ↦ k^2 * dist (v x) (v y)^2
  have Fi : LmtvPairIntegrable Ω t F := by
    have mD := ((hbM.comp measurable_snd).sub (hbM.comp measurable_fst))
    apply lmtvPairIntegrable_of_bounded_measurable hΩ.measurableSet hΩV t (A := F) (mD.mul mD)
      (C := (2*N)^2) (by positivity)
    intro x hx y hy
    have bn := (norm_sub_le (b y) (b x)).trans (by linarith [bb x hx,bb y hy] : ‖b y‖+‖b x‖ ≤ 2*N)
    change ‖(b y-b x)*(b y-b x)‖ ≤ _
    rw [norm_mul, ← pow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) bn 2
  have Hi : LmtvPairIntegrable Ω t H := by
    apply lmtvPairIntegrable_of_bounded_measurable hΩ.measurableSet hΩV t (A := H) (cv.const_mul _)
      (C := k^2*C) (by positivity)
    intro x hx y hy
    rw [show H x y = k^2 * dist (v x) (v y)^2 from rfl, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (bv x hx y hy) (sq_nonneg _)
  have zeroI : LmtvPairIntegrable Ω t (fun _ _ ↦ 0) :=
    ⟨fun _ _ ↦ by simp [IntegrableOn], by simp⟩
  have p : lmtvPair Ω t F ≤ lmtvPair Ω t H := by
    have J := lmtv_pair_inequality hΩ.measurableSet t Fi zeroI Hi
      (fun x hx y hy ↦ by
        have kE := (bounded_evi_shifted_estimates evi hE dec contr semigroup M₀ osc δ₀
          (w y) (w x) (φ y) (φ x) (hφ y hy) (hφ x hx)).2
        rw [← hv y hy, ← hv x hx, ← hb y hy, ← hb x hx, dist_comm] at kE
        have kS := pow_le_pow_left₀ (abs_nonneg _) kE 2
        rw [mul_pow,sq_abs] at kS
        simpa only [F,H,k,add_zero,pow_two] using kS)
    simpa [lmtvPair] using J
  have cp : 0 < lmtvCd d := lmtvCd_pos hd
  have D : 0 < lmtvCd d*t^(d+2) := mul_pos cp (pow_pos ht _)
  have p' := div_le_div_of_nonneg_right p D.le
  have hh : lmtvPair Ω t H = k^2 * lmtvPair Ω t (fun x y ↦ dist (v x) (v y)^2) := by
    simp_rw [H,lmtvPair,integral_const_mul]
  rw [hh] at p'
  have R : lmtvPair Ω t F / (lmtvCd d*t^(d+2)) = lmtvScalarApprox Ω t b b := rfl
  rw [R, ← movingDQ_energy_eq hΩ hbM mb ht, mul_div_assoc] at p'
  have Q : lmtvPair Ω t (fun x y ↦ dist (v x) (v y)^2) / (lmtvCd d*t^(d+2)) =
      2 * lmtvDirApprox Ω t (fun x y ↦ dist (v x) (v y)^2) := by
    unfold lmtvDirApprox lmtvPair
    field_simp [ne_of_gt cp, ht.ne'] <;> ring
  rw [Q] at p'
  have ba := (p'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left te
    (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg k)))
  change _ / lmtvCd d ≤ k^2 * (2 * B) at ba
  convert (div_le_iff₀ cp).mp ba using 1 <;> dsimp [A] <;> ring

theorem entropy_energy_realizes_weak_gradient {Y : Type*} [MetricSpace Y]
    (hd : 0 < d) {Ω : Set E} (hΩ : IsOpen Ω) (hΩV : ℒ Ω < ∞)
    {S : ℝ → Y → Y} {Ent : Y → ℝ}
    (evi : IntegratedEVI (fun x y ↦ dist x y ^ 2) Ent S)
    (hE : LowerSemicontinuous Ent)
    (dec : ∀ x : Y, AntitoneOn (fun t ↦ Ent (S t x)) (Ici 0))
    (contr : ∀ r ≥ (0:ℝ), ∀ x y, dist (S r x) (S r y) ≤ dist x y)
    (semigroup : ∀ r s, 0 ≤ r → 0 ≤ s → ∀ x, S (r+s) x = S r (S s x))
    {M : ℝ} (M₀ : 0 ≤ M) (osc : ∀ x y, Ent x-Ent y ≤ M)
    {δ : ℝ} (δ₀ : 0 < δ) {w : E → Y} {φ : E → ℝ} (hφ : ∀ x ∈ Ω, 0 ≤ φ x)
    (v : E → Y) (hv : ∀ x ∈ Ω, v x = S (δ+φ x) (w x))
    (b : E → ℝ) (hb : ∀ x ∈ Ω, b x = Ent (v x))
    (hbM : Measurable b) (mb : MemLp b 2 ℒ)
    {N C : ℝ} (hN : 0 ≤ N) (hC : 0 ≤ C)
    (bb : ∀ x ∈ Ω, ‖b x‖ ≤ N)
    (cv : Measurable (fun p : E × E ↦ dist (v p.1) (v p.2)^2))
    (bv : ∀ x ∈ Ω, ∀ y ∈ Ω, dist (v x) (v y)^2 ≤ C)
    {En : ℝ}
    (hNew : Tendsto (fun t ↦ lmtvDirApprox Ω t (fun x y ↦ dist (v x) (v y)^2))
      (𝓝[>] 0) (𝓝 En)) :
    ∃ G : E → E, MemLp G 2 ℒ ∧
      ∀ z : E, weakDirectionalDerivative ℒ Ω z b (directionGrad G z) := by
  apply entropy_energy_realizes_weak_gradient_of_eventually_bounded hd hΩ hΩV evi hE dec
    contr semigroup M₀ osc δ₀ hφ v hv b hb hbM mb hN hC bb cv bv
    (B := max En 0 + 1) (by positivity)
  apply (hNew.eventually (gt_mem_nhds (by linarith [le_max_left En 0] : En < max En 0+1))).mono
  exact fun _ h ↦ h.le

#print axioms movingDQ_energy_eq
#print axioms entropy_energy_realizes_weak_gradient_of_eventually_bounded
#print axioms entropy_energy_realizes_weak_gradient
end
end WassersteinHarmonicMapUniqueness
