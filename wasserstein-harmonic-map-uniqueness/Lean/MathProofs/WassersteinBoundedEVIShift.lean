import MathProofs.WassersteinEVISpeedFromBound
import Mathlib.Topology.Semicontinuous

/-! The difference estimates and shifted boundary values needed in
the bounded entropy comparison follow from a bounded EVI semigroup
once its existence is known. -/
open Set Filter
open scoped Topology NNReal
namespace WassersteinHarmonicMapUniqueness
variable {Y : Type*} [PseudoMetricSpace Y]

theorem positive_time_continuousOn_energy_right {S : ℝ → Y → Y} {E : Y → ℝ}
    (hE : LowerSemicontinuous E)
    (dec : ∀ x : Y, AntitoneOn (fun t ↦ E (S t x)) (Ici 0))
    {δ : ℝ} (hδ : 0 ≤ δ) {x : Y} {t : ℝ} (ht : δ ≤ t)
    (orbit : ContinuousOn (fun r ↦ S r x) (Ici δ)) :
    Tendsto (fun s ↦ E (S s x)) (𝓝[>] t) (𝓝 (E (S t x))) := by
  have ev : ∀ᶠ s : ℝ in 𝓝[>] t, t < s := self_mem_nhdsWithin
  have lam : Tendsto (fun s ↦ S s x) (𝓝[>] t) (𝓝 (S t x)) :=
    (orbit t ht).tendsto.mono_left (nhdsWithin_mono t (fun _ h ↦ ht.trans h.le))
  rw [tendsto_order]
  constructor
  · intro a ha
    exact lam.eventually (hE _ a ha)
  · intro a ha
    exact ev.mono fun s hs ↦ (dec x (hδ.trans ht) (hδ.trans (ht.trans hs.le)) hs.le).trans_lt ha

theorem bounded_evi_shifted_estimates {S : ℝ → Y → Y} {E : Y → ℝ}
    (evi : IntegratedEVI (fun x y ↦ dist x y ^ 2) E S)
    (hE : LowerSemicontinuous E)
    (dec : ∀ x : Y, AntitoneOn (fun t ↦ E (S t x)) (Ici 0))
    (contr : ∀ r ≥ (0:ℝ), ∀ x y, dist (S r x) (S r y) ≤ dist x y)
    (semigroup : ∀ r s, 0 ≤ r → 0 ≤ s → ∀ x, S (r+s) x = S r (S s x))
    {M : ℝ} (M₀ : 0 ≤ M) (osc : ∀ x y, E x-E y ≤ M)
    {δ : ℝ} (δ₀ : 0 < δ) :
    let C := Real.sqrt (4*M/δ)
    ∀ x y : Y, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      dist (S (δ+a) x) (S (δ+b) y) ≤ dist x y + C*|a-b| ∧
      |E (S (δ+a) x)-E (S (δ+b) y)| ≤ C*dist (S (δ+a) x) (S (δ+b) y) := by
  let C : ℝ≥0 := ⟨Real.sqrt (4*M/δ),Real.sqrt_nonneg _⟩
  have speed (x : Y) : LipschitzOnWith C (fun r ↦ S r x) (Ici δ) :=
    bounded_evi_orbit_lipschitz evi dec contr semigroup M₀ osc δ₀ x
  have R (x : Y) (r : ℝ) (hr : δ ≤ r) :
      Tendsto (fun u ↦ E (S u x)) (𝓝[>] r) (𝓝 (E (S r x))) :=
    positive_time_continuousOn_energy_right hE dec δ₀.le hr (speed x).continuousOn
  dsimp only
  intro x y a b ha hb
  exact ⟨shifted_flow_two_point_bound δ₀.le a b ha hb x y contr (speed y),
    evi_positive_time_energy_distance_bound evi dec δ₀.le (le_add_of_nonneg_right ha)
      (le_add_of_nonneg_right hb) speed R x y⟩

theorem bounded_evi_shifted_trace {I : Type*} {l : Filter I}
    {S : ℝ → Y → Y} {E : Y → ℝ}
    (evi : IntegratedEVI (fun x y ↦ dist x y ^ 2) E S)
    (hE : LowerSemicontinuous E)
    (dec : ∀ x : Y, AntitoneOn (fun t ↦ E (S t x)) (Ici 0))
    (contr : ∀ r ≥ (0:ℝ), ∀ x y, dist (S r x) (S r y) ≤ dist x y)
    (semigroup : ∀ r s, 0 ≤ r → 0 ≤ s → ∀ x, S (r+s) x = S r (S s x))
    {M : ℝ} (M₀ : 0 ≤ M) (osc : ∀ x y, E x-E y ≤ M)
    {δ : ℝ} (δ₀ : 0 < δ) {φ : I → ℝ} {w : I → Y} {g : Y}
    (wlim : Tendsto w l (𝓝 g)) (φlim : Tendsto φ l (𝓝 0))
    (nonneg : ∀ᶠ i in l, 0 ≤ φ i) :
    Tendsto (fun i ↦ S (δ + φ i) (w i)) l (𝓝 (S δ g)) ∧
    Tendsto (fun i ↦ E (S (δ + φ i) (w i))) l (𝓝 (E (S δ g))) := by
  have core := bounded_evi_shifted_estimates evi hE dec contr semigroup M₀ osc δ₀
  have speed := bounded_evi_orbit_lipschitz evi dec contr semigroup M₀ osc δ₀ g
  have h := inward_shift_flow_trace wlim φlim nonneg δ₀.le
    (speed.continuousOn δ (Set.left_mem_Ici)) contr
  refine ⟨h,inward_shift_energy_trace (C := Real.sqrt (4*M/δ)) h ?_⟩
  filter_upwards [nonneg] with i hi
  simpa only [add_zero] using (core (w i) g (φ i) 0 hi le_rfl).2

theorem bounded_evi_orbit_initial_continuity {S : ℝ → Y → Y} {E : Y → ℝ}
    (evi : IntegratedEVI (fun x y ↦ dist x y ^ 2) E S)
    (dec : ∀ x : Y, AntitoneOn (fun t ↦ E (S t x)) (Ici 0))
    {M : ℝ} (M₀ : 0 ≤ M) (osc : ∀ x y, E x-E y ≤ M) (x : Y) :
    ContinuousWithinAt (fun t ↦ S t x) (Ici 0) 0 := by
  change Tendsto (fun t ↦ S t x) (𝓝[Ici 0] 0) (𝓝 (S 0 x))
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ev : ∀ᶠ t : ℝ in 𝓝[Ici 0] 0, 0 ≤ t := self_mem_nhdsWithin
  have I : Tendsto (fun t : ℝ ↦ t) (𝓝[Ici 0] 0) (𝓝 0) := nhdsWithin_le_nhds
  have N : Tendsto (fun t : ℝ ↦ 2*t*M) (𝓝[Ici 0] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (((tendsto_const_nhds (x := (2:ℝ))).mul I).mul (tendsto_const_nhds (x := M)))
  have Q : Tendsto (fun t : ℝ ↦ Real.sqrt (2*t*M)) (𝓝[Ici 0] 0) (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp N
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Q
    (Eventually.of_forall fun _ ↦ dist_nonneg) (ev.mono fun t ht ↦ ?_)
  have H := integrated_evi_step_sq evi dec x (by norm_num : (0:ℝ) ≤ 0) ht
  rw [sub_zero, dist_comm] at H
  have R := H.trans (mul_le_mul_of_nonneg_left (osc (S 0 x) (S t x)) (by positivity))
  by_contra! no
  have S := pow_lt_pow_left₀ no (Real.sqrt_nonneg (2*t*M)) (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt (mul_nonneg (by positivity) M₀)] at S
  exact (not_lt_of_ge R) S

theorem bounded_evi_unshifted_limit_trace {I : Type*} {l : Filter I}
    {S : ℝ → Y → Y} {E : Y → ℝ}
    (evi : IntegratedEVI (fun x y ↦ dist x y ^ 2) E S)
    (dec : ∀ x : Y, AntitoneOn (fun t ↦ E (S t x)) (Ici 0))
    (contr : ∀ r ≥ (0:ℝ), ∀ x y, dist (S r x) (S r y) ≤ dist x y)
    (S0 : ∀ x, S 0 x = x)
    {M : ℝ} (M₀ : 0 ≤ M) (osc : ∀ x y, E x-E y ≤ M)
    {φ : I → ℝ} {w : I → Y} {g : Y}
    (wlim : Tendsto w l (𝓝 g)) (φlim : Tendsto φ l (𝓝 0))
    (nonneg : ∀ᶠ i in l, 0 ≤ φ i) :
    Tendsto (fun i ↦ S (φ i) (w i)) l (𝓝 g) := by
  simpa only [zero_add,S0] using inward_shift_flow_trace wlim φlim nonneg
    (by norm_num : (0:ℝ) ≤ 0) (bounded_evi_orbit_initial_continuity evi dec M₀ osc g) contr

#print axioms positive_time_continuousOn_energy_right
#print axioms bounded_evi_shifted_estimates
#print axioms bounded_evi_shifted_trace
#print axioms bounded_evi_orbit_initial_continuity
#print axioms bounded_evi_unshifted_limit_trace
end WassersteinHarmonicMapUniqueness
