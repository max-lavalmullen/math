import MathProofs.WassersteinEVISlopeFromSpeed

/-! A bounded integrated EVI semigroup has uniform positive-time speed.
A discrete energy estimate, contraction, and summation avoid assuming
a metric derivative in the proof. -/
open MeasureTheory Set Filter
open scoped Topology BigOperators NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Y : Type*} [PseudoMetricSpace Y]

theorem integrated_evi_step_sq {S : ℝ → Y → Y} {E : Y → ℝ}
    (evi : IntegratedEVI (fun x y ↦ dist x y ^ 2) E S)
    (dec : ∀ x : Y, AntitoneOn (fun t ↦ E (S t x)) (Ici 0))
    (x : Y) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (S s x) (S t x)^2 ≤ 2*(t-s)*(E (S s x)-E (S t x)) := by
  obtain ⟨iE, I⟩ := evi x (S s x) hs hst
  have B : (t-s)*(E (S t x)-E (S s x)) ≤ ∫ r in s..t, E (S r x)-E (S s x) := by
    have h := intervalIntegral.integral_mono_on hst
      (intervalIntegrable_const (c := E (S t x)-E (S s x))) (iE.sub intervalIntegrable_const)
      (fun r hr ↦ sub_le_sub_right (dec x (hs.trans hr.1) (hs.trans hst) hr.2) _)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
  simp only [dist_self,zero_pow (by decide : (2:ℕ) ≠ 0), zero_div] at I
  rw [dist_comm (S t x) (S s x)] at I
  linarith only [I,B]

theorem contractive_semigroup_step_sq_sum {S : ℝ → Y → Y} {E : Y → ℝ}
    (evi : IntegratedEVI (fun x y ↦ dist x y ^ 2) E S)
    (dec : ∀ x : Y, AntitoneOn (fun t ↦ E (S t x)) (Ici 0))
    (contr : ∀ r ≥ (0:ℝ), ∀ x y, dist (S r x) (S r y) ≤ dist x y)
    (semigroup : ∀ r s, 0 ≤ r → 0 ≤ s → ∀ x, S (r+s) x = S r (S s x))
    (x : Y) {h t : ℝ} (hh : 0 ≤ h) (n : ℕ) (hn : (n:ℝ)*h ≤ t) :
    (n:ℝ) * dist (S t x) (S (t+h) x)^2 ≤
      2*h*(E (S 0 x)-E (S ((n:ℝ)*h) x)) := by
  have step (j : ℕ) (hj : j ∈ Finset.range n) :
      dist (S t x) (S (t+h) x)^2 ≤
        2*h*(E (S ((j:ℝ)*h) x)-E (S (((j+1:ℕ):ℝ)*h) x)) := by
    have jn : (j:ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hj0 : 0 ≤ (j:ℝ)*h := mul_nonneg (Nat.cast_nonneg _) hh
    have jht : (j:ℝ)*h ≤ t := (mul_le_mul_of_nonneg_right jn hh).trans hn
    have dt : 0 ≤ t-(j:ℝ)*h := sub_nonneg.mpr jht
    have A := contr (t-(j:ℝ)*h) dt (S ((j:ℝ)*h) x) (S ((j:ℝ)*h+h) x)
    rw [← semigroup _ _ dt hj0, ← semigroup _ _ dt (add_nonneg hj0 hh),
      sub_add_cancel, show t-(j:ℝ)*h+((j:ℝ)*h+h) = t+h by ring] at A
    have B := integrated_evi_step_sq evi dec x hj0 (le_add_of_nonneg_right hh)
    rw [add_sub_cancel_left] at B
    convert (pow_le_pow_left₀ dist_nonneg A 2).trans B using 2 <;>
      push_cast <;> ring
  have H := Finset.sum_le_sum step
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at H
  rw [← Finset.mul_sum] at H
  have e : (∑ j ∈ Finset.range n, (E (S ((j:ℝ)*h) x)-E (S (((j+1:ℕ):ℝ)*h) x))) =
      E (S 0 x)-E (S ((n:ℝ)*h) x) := by
    have Z := Finset.sum_range_sub (fun j : ℕ ↦ E (S ((j:ℝ)*h) x)) n
    calc
      _ = -(∑ j ∈ Finset.range n,
          (E (S (((j+1:ℕ):ℝ)*h) x)-E (S ((j:ℝ)*h) x))) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = _ := by rw [Z]; simp
  rw [e] at H
  exact H

theorem bounded_evi_short_step_speed {S : ℝ → Y → Y} {E : Y → ℝ}
    (evi : IntegratedEVI (fun x y ↦ dist x y ^ 2) E S)
    (dec : ∀ x : Y, AntitoneOn (fun t ↦ E (S t x)) (Ici 0))
    (contr : ∀ r ≥ (0:ℝ), ∀ x y, dist (S r x) (S r y) ≤ dist x y)
    (semigroup : ∀ r s, 0 ≤ r → 0 ≤ s → ∀ x, S (r+s) x = S r (S s x))
    {M : ℝ} (M₀ : 0 ≤ M) (osc : ∀ x y, E x-E y ≤ M)
    {δ t h : ℝ} (δ₀ : 0 < δ) (ht : δ ≤ t) (hh : 0 ≤ h) (hδ : 2*h ≤ δ) (x : Y) :
    dist (S t x) (S (t+h) x) ≤ Real.sqrt (4*M/δ) * h := by
  rcases eq_or_lt_of_le hh with rfl | hh'
  · simp
  let n := ⌊δ/h⌋₊
  have hn : (n:ℝ)*h ≤ δ :=
    (le_div_iff₀ hh').mp (Nat.floor_le (div_nonneg δ₀.le hh))
  have A : δ < ((n:ℝ)+1)*h := (div_lt_iff₀ hh').mp (Nat.lt_floor_add_one (δ/h))
  have B : δ ≤ (2*h)*(n:ℝ) := by nlinarith only [A,hδ]
  let d := dist (S t x) (S (t+h) x)
  have U : (n:ℝ)*d^2 ≤ 2*h*M :=
    (contractive_semigroup_step_sq_sum evi dec contr semigroup x hh n (hn.trans ht)).trans
      (mul_le_mul_of_nonneg_left (osc _ _) (by positivity))
  have Q : δ*d^2 ≤ 4*M*h^2 := by
    calc
      _ ≤ ((2*h)*(n:ℝ))*d^2 := mul_le_mul_of_nonneg_right B (sq_nonneg _)
      _ = (2*h)*((n:ℝ)*d^2) := by ring
      _ ≤ (2*h)*(2*h*M) := mul_le_mul_of_nonneg_left U (by positivity)
      _ = _ := by ring
  have sq : (Real.sqrt (4*M/δ) * h)^2 = (4*M/δ)*h^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have z : d^2 ≤ (Real.sqrt (4*M/δ) * h)^2 := by
    rw [sq, div_mul_eq_mul_div, le_div_iff₀ δ₀]
    linarith only [Q]
  by_contra! N
  have k := pow_lt_pow_left₀ N (by positivity : 0 ≤ Real.sqrt (4*M/δ)*h) (by decide : (2:ℕ) ≠ 0)
  exact (not_lt_of_ge z) k

theorem bounded_evi_orbit_lipschitz {S : ℝ → Y → Y} {E : Y → ℝ}
    (evi : IntegratedEVI (fun x y ↦ dist x y ^ 2) E S)
    (dec : ∀ x : Y, AntitoneOn (fun t ↦ E (S t x)) (Ici 0))
    (contr : ∀ r ≥ (0:ℝ), ∀ x y, dist (S r x) (S r y) ≤ dist x y)
    (semigroup : ∀ r s, 0 ≤ r → 0 ≤ s → ∀ x, S (r+s) x = S r (S s x))
    {M : ℝ} (M₀ : 0 ≤ M) (osc : ∀ x y, E x-E y ≤ M)
    {δ : ℝ} (δ₀ : 0 < δ) (x : Y) :
    LipschitzOnWith ⟨Real.sqrt (4*M/δ),Real.sqrt_nonneg _⟩ (fun t ↦ S t x) (Ici δ) := by
  let C := Real.sqrt (4*M/δ)
  have one (t s : ℝ) (ht : δ ≤ t) (hts : t ≤ s) :
      dist (S t x) (S s x) ≤ C*(s-t) := by
    obtain ⟨m,hm⟩ := exists_nat_gt (2*(s-t)/δ)
    have hm0 : 0 < (m:ℝ) := (div_nonneg (by linarith) δ₀.le).trans_lt hm
    let h := (s-t)/(m:ℝ)
    have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hts) hm0.le
    have hδ : 2*h ≤ δ := by
      have H := (div_lt_iff₀ δ₀).mp hm
      dsimp only [h]
      rw [← mul_div_assoc,div_le_iff₀ hm0]
      linarith only [H]
    have step (j : ℕ) :
        dist (S (t+(j:ℝ)*h) x) (S (t+((j+1:ℕ):ℝ)*h) x) ≤ C*h := by
      have H := bounded_evi_short_step_speed evi dec contr semigroup M₀ osc δ₀
        (ht.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh))) hh hδ x
      simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc,C] using H
    have steps (j : ℕ) : dist (S t x) (S (t+(j:ℝ)*h) x) ≤ C*((j:ℝ)*h) := by
      induction j with
      | zero => simp
      | succ j ih =>
          have R := (dist_triangle (S t x) (S (t+(j:ℝ)*h) x)
            (S (t+((j+1:ℕ):ℝ)*h) x)).trans (add_le_add ih (step j))
          convert R using 1
          push_cast
          ring
    have mh : (m:ℝ)*h = s-t := by dsimp only [h]; field_simp
    simpa only [mh,show t+(s-t) = s by ring] using steps m
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  change dist (S t x) (S s x) ≤ C*dist t s
  rw [Real.dist_eq]
  rcases le_total t s with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact one t s ht h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),dist_comm]
    exact one s t hs h

#print axioms integrated_evi_step_sq
#print axioms contractive_semigroup_step_sq_sum
#print axioms bounded_evi_short_step_speed
#print axioms bounded_evi_orbit_lipschitz
end
end WassersteinHarmonicMapUniqueness
