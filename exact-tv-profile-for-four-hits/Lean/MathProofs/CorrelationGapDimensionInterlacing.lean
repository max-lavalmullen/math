import MathProofs.CorrelationGapAlmostIndependentDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
open scoped BigOperators
namespace OddGain

theorem small_pos_power (x : ℝ) (k : ℕ) (hx : 0 ≤ x)
    (hsmall : (k : ℝ) * x ≤ 1 / 2) :
    (1 + x)^k ≤ 1 + 2 * (k : ℝ) * x := by
  have h (j : ℕ) : (1 - (j : ℝ) * x) * (1 + x)^j ≤ 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      calc
        (1 - ((j : ℝ) + 1) * x) * ((1 + x)^j * (1 + x)) =
            ((1 - ((j : ℝ) + 1) * x) * (1 + x)) * (1 + x)^j := by ring
        _ ≤ (1 - (j : ℝ) * x) * (1 + x)^j := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hh : 0 ≤ ((j : ℝ) + 1) * (x*x) := by positivity
          nlinarith only [hh]
        _ ≤ 1 := ih
  have hv : 0 ≤ (k : ℝ) * x := mul_nonneg (by positivity) hx
  have hfactor : 0 < 1 - (k : ℝ) * x := by linarith
  have hprod : 1 ≤ (1 - (k : ℝ) * x) * (1 + 2 * (k : ℝ) * x) := by
    have hh := mul_nonneg hv (show 0 ≤ 1 - 2 * ((k : ℝ)*x) by linarith)
    nlinarith only [hh]
  apply le_of_mul_le_mul_left _ hfactor
  exact (h k).trans hprod

/-- Uniform bounds for the normalized gain derivative on the trial interval. -/
theorem derivative_sandwich (a q s u d : ℝ) (n k : ℕ)
    (ha : 0 < a) (hq : 0 < q) (hs : 0 < s) (hn : 0 < n)
    (hs_eq : s = (n : ℝ) * a) (hu : u * q^k = a^k)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hds : d ≤ s)
    (hsmall : (k : ℝ) * (d / ((n : ℝ) * q)) ≤ 1/2) :
    let gain := (1-d) * (a - d/(n : ℝ))^k - d * (q + d/(n : ℝ))^k
    q^k * (u - d - u*(1+(k : ℝ)/s)*d - 2*(k : ℝ)/((n : ℝ)*q)*d^2) ≤ gain
      ∧ gain ≤ q^k * (u - d) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd_a : d / (n : ℝ) ≤ a := (div_le_iff₀ hn').2 (by simpa [hs_eq, mul_comm] using hds)
  have hz : 0 ≤ d/s := div_nonneg hd hs.le
  have hqk : 0 ≤ q^k := by positivity
  have hak : 0 ≤ a^k := by positivity
  have h₁ : a - d/(n : ℝ) = a*(1-d/s) := by rw [hs_eq]; field_simp; ring
  have h₂ : q + d/(n : ℝ) = q*(1+d/((n : ℝ)*q)) := by field_simp; ring
  have hbern := one_add_mul_le_pow (a := -(d/s)) (by
    have : d/s ≤ 1 := (div_le_iff₀ hs).2 (by simpa using hds)
    linarith) k
  rw [← sub_eq_add_neg] at hbern
  have hbern' : 1 - (k : ℝ) * (d/s) ≤ (1-d/s)^k := by simpa [sub_eq_add_neg] using hbern
  have hbelow : a^k * (1-(1+(k : ℝ)/s)*d) ≤ (1-d)*(a-d/(n : ℝ))^k := by
    rw [h₁, mul_pow]
    have hcross := mul_nonneg hd (mul_nonneg (by positivity : 0 ≤ (k : ℝ)) hz)
    calc
      a^k * (1-(1+(k : ℝ)/s)*d) ≤ a^k * ((1-d)*(1-(k : ℝ)*(d/s))) := by
        apply mul_le_mul_of_nonneg_left _ hak
        simp only [div_eq_mul_inv] at hcross ⊢
        nlinarith only [hcross]
      _ ≤ a^k * ((1-d)*(1-d/s)^k) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbern' (by linarith)) hak
      _ = (1-d)*(a^k*(1-d/s)^k) := by ring
  have hp := small_pos_power (d/((n : ℝ)*q)) k (by positivity) hsmall
  have habove : d*(q+d/(n : ℝ))^k ≤ d*(q^k*(1+2*(k : ℝ)*(d/((n : ℝ)*q)))) := by
    rw [h₂, mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hqk) hd
  have hupp : (1-d)*(a-d/(n : ℝ))^k ≤ a^k := by
    calc
      _ ≤ 1*(a-d/(n : ℝ))^k := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (sub_nonneg.mpr hd_a) _)
      _ ≤ a^k := by
        rw [one_mul]
        exact pow_le_pow_left₀ (sub_nonneg.mpr hd_a) (by linarith [div_nonneg hd hn'.le]) _
  have hlow : d*q^k ≤ d*(q+d/(n : ℝ))^k := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hq.le (by simp [div_nonneg hd hn'.le]) _) hd
  dsimp
  constructor
  · calc
      _ = a^k*(1-(1+(k : ℝ)/s)*d) - d*(q^k*(1+2*(k : ℝ)*(d/((n : ℝ)*q)))) := by
        rw [← hu]
        ring
      _ ≤ _ := sub_le_sub hbelow habove
  · calc
      _ ≤ a^k - d*q^k := sub_le_sub hupp hlow
      _ = _ := by rw [←hu]; ring

#print axioms small_pos_power
#print axioms derivative_sandwich

/-- Two explicit scalar comparisons, applied to the optimizing odd trial. -/
theorem comparison (H f : ℝ → ℝ) (u qk c b r : ℝ)
    (hqk : 0 ≤ qk) (hr : r ∈ Set.Icc 0 u)
    (hd : ∀ z, HasDerivAt H (f z) z)
    (h0 : H 0 = 0) (hmax : H u ≤ H r)
    (h : ∀ z ∈ Set.Icc 0 u, qk*(u-z-u*c*z-b*z^2) ≤ f z ∧ f z ≤ qk*(u-z)) :
    qk * (u^2/2) * (1-u*(c+2*b/3)) ≤ H r ∧ H r ≤ qk*(u^2/2) := by
  let P (z : ℝ) := qk * (u*z - z^2/2 - u*c*z^2/2 - b*z^3/3)
  let Q (z : ℝ) := qk * (u*z - z^2/2)
  have hQ (z : ℝ) : HasDerivAt Q (qk*(u-z)) z := by
    have hz := hasDerivAt_id z
    have hh := (((hz.const_mul u).sub ((hz.pow 2).div_const 2)).const_mul qk)
    convert hh using 1 <;> simp
  have hP (z : ℝ) : HasDerivAt P (qk*(u-z-u*c*z-b*z^2)) z := by
    have hz := hasDerivAt_id z
    have hh := (((((hz.const_mul u).sub ((hz.pow 2).div_const 2)).sub
      ((((hz.pow 2).const_mul (u*c))).div_const 2)).sub
      (((hz.pow 3).const_mul b).div_const 3)).const_mul qk)
    convert hh using 1 <;> simp <;> (ring <;> exact Or.inl True.intro)
  have hcontH : Continuous H := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
  have hcontQ : Continuous Q := continuous_iff_continuousAt.mpr (fun z => (hQ z).continuousAt)
  have hcontP : Continuous P := continuous_iff_continuousAt.mpr (fun z => (hP z).continuousAt)
  have mono1 : MonotoneOn (fun z => H z - P z) (Set.Icc 0 u) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => f z-qk*(u-z-u*c*z-b*z^2)) (convex_Icc ..)
    · exact (hcontH.sub hcontP).continuousOn
    · intro z _; exact ((hd z).sub (hP z)).hasDerivWithinAt
    · intro z hz; exact sub_nonneg.mpr (h z (interior_subset hz)).1
  have mono2 : MonotoneOn (fun z => Q z-H z) (Set.Icc 0 u) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => qk*(u-z)-f z) (convex_Icc ..)
    · exact (hcontQ.sub hcontH).continuousOn
    · intro z _; exact ((hQ z).sub (hd z)).hasDerivWithinAt
    · intro z hz; exact sub_nonneg.mpr (h z (interior_subset hz)).2
  have hu : 0 ≤ u := hr.1.trans hr.2
  have hmem0 : (0:ℝ) ∈ Set.Icc 0 u := ⟨le_rfl, hu⟩
  have hmemu : u ∈ Set.Icc 0 u := ⟨hu,le_rfl⟩
  have a := mono1 hmem0 hmemu hu
  have b' := mono2 hmem0 hr hr.1
  dsimp [P] at a
  dsimp [Q] at b'
  rw [h0] at a b'
  have upper : u*r-r^2/2 ≤ u^2/2 := by nlinarith only [sq_nonneg (u-r)]
  constructor
  · apply le_trans _ hmax
    nlinarith only [a]
  · apply le_trans _ (mul_le_mul_of_nonneg_left upper hqk)
    nlinarith only [b']

#print axioms comparison

theorem setup {m : ℕ} (hm : 4 ≤ m) {s a q v : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (ha : a = s/((m : ℝ)+1))
    (hq : q = 1-a) (hv : v = (a/q)^(m-1)) :
    0 < a ∧ 0 < q ∧ 0 < v ∧ v ≤ s ∧
      ((m-1 : ℕ) : ℝ) * (v / (((m : ℝ)+1)*q)) ≤ 1/2 := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ)+1 := by linarith
  have hapos : 0 < a := by rw [ha]; positivity
  have ha5 : a ≤ 1/5 := by rw [ha, div_le_iff₀ hn]; linarith
  have hq5 : 4/5 ≤ q := by linarith
  have hqpos : 0 < q := by positivity
  have hbase : a/q ≤ 1/4 := (div_le_iff₀ hqpos).2 (by linarith)
  have hbasepos : 0 < a/q := by positivity
  have hdivs : a/q ≤ s := by
    rw [div_le_iff₀ hqpos, ha, div_le_iff₀ hn]
    have hprod : 1 ≤ q*((m : ℝ)+1) := by
      nlinarith only [mul_nonneg (show 0 ≤ q-4/5 by linarith)
        (show 0 ≤ (m : ℝ)+1-5 by linarith), hq5, hmR]
    nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hprod)]
  have hvbase : v ≤ a/q := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show m-1 ≠ 0 by omega)
    rw [hv, hj, pow_succ]
    have hp := pow_le_one₀ hbasepos.le (show a/q ≤ 1 by linarith) (n := j)
    simpa using mul_le_mul_of_nonneg_right hp hbasepos.le
  have hvpos : 0 < v := by rw [hv]; positivity
  refine ⟨hapos,hqpos,hvpos,hvbase.trans hdivs,?_⟩
  have hmk : (((m-1 : ℕ) : ℝ)) ≤ (m : ℝ)+1 := by
    have aux : m - 1 ≤ m := Nat.sub_le _ _
    exact (show (((m-1 : ℕ) : ℝ)) ≤ (m:ℝ) by exact_mod_cast aux).trans (by linarith)
  have hsmall := hvbase.trans hbase
  rw [← mul_div_assoc, div_le_iff₀ (mul_pos hn hqpos)]
  calc
    (((m-1 : ℕ) : ℝ)) * v ≤ ((m : ℝ)+1) * (1/4) :=
      mul_le_mul hmk hsmall hvpos.le hn.le
    _ ≤ (1/2) * (((m : ℝ)+1)*q) := by
      nlinarith only [mul_nonneg hn.le (show 0 ≤ q/2-1/4 by linarith)]

#print axioms setup

theorem quadratic_gain (H : ℝ → ℝ) (m : ℕ) (hm : 4 ≤ m) (s r : ℝ)
    (hs : 0 < s) (hs' : s ≤ 1) (hr : r ∈ Set.Icc 0 s) (h0 : H 0 = 0)
    (a q v : ℝ) (ha : a = s/((m : ℝ)+1)) (hq : q = 1-a) (hv : v = (a/q)^(m-1))
    (f : ℝ → ℝ)
    (hf : ∀ d, f d = (1-d)*(a-d/((m : ℝ)+1))^(m-1) - d*(q+d/((m : ℝ)+1))^(m-1))
    (hd : ∀ d, HasDerivAt H (f d) d) (hroot : f r = 0) (hmax : H v ≤ H r) :
    let c := 1+((m-1 : ℕ) : ℝ)/s
    let b := 2*((m-1 : ℕ) : ℝ)/(((m : ℝ)+1)*q)
    q^(m-1)*(v^2/2)*(1-v*(c+2*b/3)) ≤ H r ∧ H r ≤ q^(m-1)*(v^2/2) := by
  obtain ⟨ha0,hq0,hv0,hvs,hsmall⟩ := setup hm hs hs' ha hq hv
  let n := m+1
  let k := m-1
  have hn : 0 < n := by dsimp [n]; omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnEq : (n : ℝ) = (m : ℝ)+1 := by simp [n]
  have hs_eq : s = (n : ℝ)*a := by rw [ha, hnEq]; field_simp
  have huv : v*q^k = a^k := by rw [hv, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hq0.ne')]
  have hkq : 0 < q^k := pow_pos hq0 _
  have hrn : r / (n : ℝ) ≤ a := by rw [div_le_iff₀ hnR, mul_comm a, ←hs_eq]; exact hr.2
  have hrl : 0 ≤ r / (n : ℝ) := div_nonneg hr.1 hnR.le
  have hrk : r*q^k ≤ v*q^k := by
    rw [huv]
    calc
      _ ≤ r*(q+r/(n : ℝ))^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le (by linarith) _) hr.1
      _ = (1-r)*(a-r/(n : ℝ))^k := by
        have he := (hf r).symm.trans hroot
        rw [hnEq]
        dsimp [k]
        linarith only [he]
      _ ≤ 1*a^k := mul_le_mul (by linarith [hr.1]) (pow_le_pow_left₀ (sub_nonneg.mpr hrn)
        (by linarith) _) (pow_nonneg (sub_nonneg.mpr hrn) _) (by norm_num)
      _ = _ := one_mul _
  have hrv : r ≤ v := le_of_mul_le_mul_right hrk hkq
  have bounds (d) (hmem : d ∈ Set.Icc 0 v) :=
    derivative_sandwich a q s v d n k ha0 hq0 hs hn hs_eq huv hmem.1
      (hmem.2.trans (hvs.trans hs')) (hmem.2.trans hvs) (by
        have aux := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmem.2 (show 0 ≤ (n : ℝ)*q by positivity))
          (show 0 ≤ (k : ℝ) by positivity)
        rw [hnEq] at aux
        rw [hnEq]; exact aux.trans hsmall)
  dsimp
  apply comparison H f v (q^k) _ _ r hkq.le ⟨hr.1,hrv⟩ hd h0 hmax
  intro d hmem
  rw [hf d, ←hnEq]
  exact bounds d hmem

#print axioms quadratic_gain
end OddGain
namespace OddGain
open ParityBalance

theorem oddHit_quadratic_gain (m : ℕ) (hm : 4 ≤ m) (s t : ℝ)
    (hs : 0 < s) (hs' : s ≤ 1)
    (ht : t ∈ Set.Icc (s/((m : ℝ)+1)) s) (hroot : oddSlope m s t = 0)
    (hmin : ∀ x ∈ Set.Icc (s/((m : ℝ)+1)) s, oddHit m s t ≤ oddHit m s x) :
    let a := s/((m : ℝ)+1)
    let q := 1-a
    let v := (a/q)^(m-1)
    let c := 1+((m-1 : ℕ) : ℝ)/s
    let b := 2*((m-1 : ℕ) : ℝ)/(((m : ℝ)+1)*q)
    let U := ((m : ℝ)/((m : ℝ)+1))*q^(m-1)*(v^2/2)
    U*(1-v*(c+2*b/3)) ≤ oddHit m s a - oddHit m s t
      ∧ oddHit m s a - oddHit m s t ≤ U := by
  let M : ℝ := m
  let a := s/(M+1)
  let q := 1-a
  let v := (a/q)^(m-1)
  let alpha := M/(M+1)
  have hm0 : 0 < m := by omega
  have hM : 0 < M := by dsimp [M]; exact_mod_cast hm0
  have hM1 : 0 < M+1 := by linarith
  have hA : 0 < alpha := by positivity
  have haS : a + alpha*s = s := by dsimp [a,alpha]; field_simp; ring
  let x (d : ℝ) := a+alpha*d
  let r := (t-a)/alpha
  have hr : r ∈ Set.Icc 0 s := by
    refine ⟨div_nonneg (sub_nonneg.mpr ht.1) hA.le, (div_le_iff₀ hA).mpr ?_⟩
    nlinarith only [ht.2, haS]
  have hxr : x r = t := by dsimp [x,r]; field_simp
  have hxv : x v ∈ Set.Icc a s := by
    have ⟨_,_,hv,hvs,_⟩ := setup hm hs hs' (rfl : a = s/(M+1))
      (rfl : q = 1-a) (rfl : v = (a/q)^(m-1))
    dsimp [x]
    refine ⟨by linarith [mul_nonneg hA.le hv.le],?_⟩
    have := mul_le_mul_of_nonneg_left hvs hA.le
    linarith only [this,haS]
  let H (d : ℝ) := (oddHit m s a - oddHit m s (x d))/alpha
  let f (d : ℝ) := -oddSlope m s (x d)
  have hd (d : ℝ) : HasDerivAt H (f d) d := by
    have hx : HasDerivAt x alpha d := by
      convert ((hasDerivAt_const d a).add ((hasDerivAt_id d).const_mul alpha)) using 1; simp
    have hh := (hasDerivAt_oddHit m hm0 s (x d)).comp d hx
    have hh2 := ((hasDerivAt_const d (oddHit m s a)).sub hh).div_const alpha
    convert hh2 using 1
    dsimp [f]
    field_simp
  have hf (d : ℝ) : f d =
      (1-d)*(a-d/((m : ℝ)+1))^(m-1) - d*(q+d/((m : ℝ)+1))^(m-1) := by
    have hy : (s-x d)/M = a-d/(M+1) := by
      dsimp [x,a,alpha]
      field_simp
      ring
    have hdiff : x d - (a-d/(M+1)) = d := by
      dsimp [x,alpha]
      field_simp
      ring
    have hf1 : 1-x d+(a-d/(M+1)) = 1-d := by linarith
    have hf2 : 1-(a-d/(M+1)) = q+d/(M+1) := by dsimp [q]; ring
    change -((x d - (s-x d)/M)*(1-(s-x d)/M)^(m-1) -
      (1-x d+(s-x d)/M)*((s-x d)/M)^(m-1)) = _
    rw [hy, hdiff, hf1,hf2]
    ring
  have hz : H 0 = 0 := by simp [H,x]
  have hfr : f r = 0 := by simp [f,hxr,hroot]
  have hHv : H v ≤ H r := by
    exact div_le_div_of_nonneg_right (sub_le_sub_left (by simpa [hxr] using hmin (x v) hxv) _) hA.le
  have hh := quadratic_gain H m hm s r hs hs' hr hz a q v rfl rfl rfl f hf hd hfr hHv
  dsimp [H] at hh
  rw [hxr] at hh
  have lo := (le_div_iff₀ hA).mp hh.1
  have hi := (div_le_iff₀ hA).mp hh.2
  dsimp
  constructor
  · convert lo using 1
    change alpha*q^(m-1)*(v^2/2)*(1-v*(1+((m-1 : ℕ) : ℝ)/s+2*(2*((m-1 : ℕ) : ℝ)/( (M+1)*q))/3)) = _
    ring
  · convert hi using 1
    change alpha*q^(m-1)*(v^2/2) = _
    ring

#print axioms oddHit_quadratic_gain
end OddGain
namespace ParityBalance

noncomputable def independentRetention (n : ℕ) (s : ℝ) : ℝ :=
  (1-(1-s/(n:ℝ))^n)/s

/-- Even the largest possible parity correction lies below the previous independent baseline. -/
theorem independent_interlacing (n : ℕ) (hn : 4 ≤ n) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) :
    independentRetention (n+1) s + (s/((n:ℝ)+1))^n/s < independentRetention n s := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, n=m+1 := ⟨n-1,by omega⟩
  subst n
  have hm3 : 3 ≤ m := by omega
  have hh := parity_correction_lt_uniform_failure_delta m (m-1) s hs hs' (by omega)
  have hq : m - 1 + 2 = m + 1 := by omega
  rw [hq] at hh
  unfold independentRetention
  have hs0 : s ≠ 0 := hs.ne'
  rw [← add_div, div_lt_div_iff_of_pos_right hs]
  simp only [Nat.cast_add, Nat.cast_one]
  change 1-(1-s/((m:ℝ)+1+1))^(m+1+1)+(s/((m:ℝ)+1+1))^(m+1) <
    1-(1-s/((m:ℝ)+1))^(m+1)
  have h : (m:ℝ)+1+1=(m:ℝ)+2 := by ring
  rw [h]
  linarith only [hh]

/-- This extends the sharp finite-dimensional ratio inequalities once the parity endpoints are supplied. -/
theorem interlacing_for_retention (R : ℕ → ℝ) (n : ℕ) (hn : 4 ≤ n) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1)
    (hlo : independentRetention n s ≤ R n)
    (hhi : R (n+1) ≤ independentRetention (n+1) s + (s/((n:ℝ)+1))^n/s) :
    R (n+1) < R n := hhi.trans_lt ((independent_interlacing n hn hs hs').trans_le hlo)

#print axioms independent_interlacing
#print axioms interlacing_for_retention
end ParityBalance
namespace ParityBalance

theorem odd_retention_between_independent (m : ℕ) (hm : 4 ≤ m) (s t : ℝ)
    (hs : 0 < s) (hs' : s ≤ 1)
    (ht : t ∈ Set.Ioo (s/((m:ℝ)+1)) s)
    (hmin : oddHit m s t ≤ oddHit m s (s/((m:ℝ)+1))) :
    independentRetention (m+1) s < oddHit m s t / s ∧
      oddHit m s t / s ≤ independentRetention (m+1) s+(s/((m:ℝ)+1))^m/s := by
  let M : ℝ := m
  let a := s/(M+1)
  let y := (s-t)/M
  have hM : 0 < M := by dsimp [M]; exact_mod_cast (show 0<m by omega)
  have hn : 0 < M+1 := by linarith
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 := (div_le_one hn).mpr (by linarith)
  have ht0 : 0 < t := ha.trans ht.1
  have ht1 : t < 1 := ht.2.trans_le hs'
  have hy : 0 < y := div_pos (sub_pos.mpr ht.2) hM
  have hy1 : y ≤ 1 := (div_le_one hM).mpr (by
    have : (4:ℝ) ≤ M := by dsimp [M]; exact_mod_cast hm
    linarith)
  let z : Fin (m+1) → ℝ := Fin.cons (1-t) (fun _ => 1-y)
  have hz (i : Fin (m+1)) : 0 ≤ z i := by
    induction i using Fin.cases with
    | zero => exact sub_nonneg.mpr ht1.le
    | succ i => exact sub_nonneg.mpr hy1
  have hh := product_le_mean_pow (m+1) (by omega) z hz
  have hp : (∏ i, z i) = (1-t)*(1-y)^m := by simp [z,Fin.prod_univ_succ]
  have hsum : (∑ i, z i)/((↑(m+1):ℝ)) = 1-a := by
    simp only [z, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,Nat.cast_one]
    change (1-t+M*(1-y))/(M+1)=1-a
    dsimp [a,y]
    field_simp
    ring
  rw [hp,hsum] at hh
  have hcor : 0 < (1-t)*y^m := mul_pos (sub_pos.mpr ht1) (pow_pos hy _)
  have hprod : 1-(1-a)^(m+1) < oddHit m s t := by
    change _ < t+(1-t)*(1-(1-y)^m+y^m)
    nlinarith only [hh,hcor]
  have hy' : (s-a)/M = a := by dsimp [a]; field_simp; ring
  have hscore : oddHit m s a = 1-(1-a)^(m+1)+(1-a)*a^m := by
    change a+(1-a)*(1-(1-(s-a)/M)^m+((s-a)/M)^m) = _
    rw [hy',pow_succ]
    ring
  have hcorr : (1-a)*a^m ≤ a^m := by
    simpa using mul_le_mul_of_nonneg_right (show 1-a ≤ 1 by linarith) (pow_nonneg ha.le m)
  unfold independentRetention
  simp only [Nat.cast_add,Nat.cast_one]
  change (1-(1-a)^(m+1))/s < _ ∧ _ ≤ (1-(1-a)^(m+1))/s+a^m/s
  constructor
  · exact div_lt_div_of_pos_right hprod hs
  · rw [← add_div]
    apply div_le_div_of_nonneg_right _ hs.le
    apply hmin.trans
    linarith only [hscore,hcorr]

theorem even_retention_between_independent (n : ℕ) (hn : 4 ≤ n) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) :
    independentRetention n s < independentRetention n s+(s/(n:ℝ))^n/s ∧
    independentRetention n s+(s/(n:ℝ))^n/s ≤
      independentRetention n s+(s/(n:ℝ))^(n-1)/s := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have ha : 0 < s/(n:ℝ) := by positivity
  have ha1 : s/(n:ℝ) ≤ 1 := (div_le_one hn0).mpr (by linarith)
  refine ⟨lt_add_of_pos_right _ (div_pos (pow_pos ha _) hs),add_le_add_left ?_ _⟩
  exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one ha.le ha1 (Nat.sub_le ..)) hs.le

#print axioms odd_retention_between_independent
#print axioms even_retention_between_independent
end ParityBalance

namespace ParityBalance

/-- The scalar values used by the even and odd sharp-retention characterizations. -/
def DimensionValue (n : ℕ) (s R : ℝ) : Prop :=
  (Even n ∧ R = independentRetention n s + (s/(n:ℝ))^n/s) ∨
  (∃ m : ℕ, ∃ t : ℝ, n=m+1 ∧ 4 ≤ m ∧ Odd n ∧
    t ∈ Set.Ioo (s/((m:ℝ)+1)) s ∧ oddHit m s t ≤ oddHit m s (s/((m:ℝ)+1)) ∧
    R = oddHit m s t/s)

theorem dimension_value_bounds {n : ℕ} (hn : 4 ≤ n) {s R : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hR : DimensionValue n s R) :
    independentRetention n s < R ∧
      R ≤ independentRetention n s+(s/(n:ℝ))^(n-1)/s := by
  rcases hR with ⟨_,rfl⟩ | ⟨m,t,rfl,hm,_,ht,hmin,rfl⟩
  · exact even_retention_between_independent n hn hs hs'
  · simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] using
      odd_retention_between_independent m hm s t hs hs' ht hmin

theorem dimension_value_strict_decrease {n : ℕ} (hn : 4 ≤ n) {s R R' : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1)
    (hR : DimensionValue n s R) (hR' : DimensionValue (n+1) s R') :
    R' < R := by
  have h := (dimension_value_bounds (show 4 ≤ n+1 by omega) hs hs' hR').2
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at h
  exact h.trans_lt ((independent_interlacing n hn hs hs').trans
    (dimension_value_bounds hn hs hs' hR).1)

#print axioms dimension_value_bounds
#print axioms dimension_value_strict_decrease
end ParityBalance

namespace DimensionPoisson

/-- Uniform real logarithmic remainder with the correct cubic scale. -/
theorem log_remainder (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    let R := -Real.log (1-x)-x-x^2/2
    0 ≤ R ∧ R ≤ x^3/(3*(1-x)) := by
  let E (t : ℝ) := -Real.log (1-t)-t-t^2/2
  let P (t : ℝ) := t^3/(3*(1-x))
  have hE (t : ℝ) (ht : t ∈ Set.Icc 0 x) : HasDerivAt E (t^2/(1-t)) t := by
    have ht1 : 0 < 1-t := by linarith [ht.2]
    have hi := hasDerivAt_id t
    have hL := (Real.hasDerivAt_log ht1.ne').comp t ((hasDerivAt_const t (1:ℝ)).sub hi)
    have hC := ((hL.neg.sub hi).sub ((hi.pow 2).div_const 2))
    convert hC using 1
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
    field_simp
    ring
  have hP (t : ℝ) : HasDerivAt P (t^2/(1-x)) t := by
    have hi := ((hasDerivAt_id t).pow 3).div_const (3*(1-x))
    convert hi using 1 <;> simp <;> field_simp [show 1-x ≠ 0 by linarith] <;> ring
  have hEc : ContinuousOn E (Set.Icc 0 x) := fun t ht => (hE t ht).continuousAt.continuousWithinAt
  have hPc : ContinuousOn P (Set.Icc 0 x) := fun t _ => (hP t).continuousAt.continuousWithinAt
  have hMono : MonotoneOn E (Set.Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => t^2/(1-t)) (convex_Icc ..) hEc
    · intro t ht; exact (hE t (interior_subset ht)).hasDerivWithinAt
    · intro t ht; have ht' : t ∈ Set.Icc 0 x := interior_subset ht
      exact div_nonneg (sq_nonneg _) (by linarith [ht'.2])
  have hDiff : MonotoneOn (fun t => P t-E t) (Set.Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => t^2/(1-x)-t^2/(1-t)) (convex_Icc ..) (hPc.sub hEc)
    · intro t ht; exact ((hP t).sub (hE t (interior_subset ht))).hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc 0 x := interior_subset ht
      apply sub_nonneg.mpr
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith [ht'.2])
  have h0 : (0:ℝ) ∈ Set.Icc 0 x := ⟨le_rfl,hx⟩
  have hX : x ∈ Set.Icc 0 x := ⟨hx,le_rfl⟩
  have h1 := hMono h0 hX hx
  have h2 := hDiff h0 hX hx
  have e0 : E 0 = 0 := by simp [E]
  have p0 : P 0 = 0 := by simp [P]
  rw [e0] at h1
  change P 0-E 0 ≤ P x-E x at h2
  rw [e0,p0] at h2
  change 0 ≤ E x ∧ E x ≤ P x
  exact ⟨h1,sub_nonneg.mp (by simpa using h2)⟩

/-- A second-order bound for the scalar exponential, via a monotone derivative comparison. -/
theorem exp_remainder (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ x-(1-Real.exp (-x)) ∧ x-(1-Real.exp (-x)) ≤ x^2/2 := by
  have hlo := Real.add_one_le_exp (-x)
  let E (t : ℝ) := t^2/2-t+1-Real.exp (-t)
  have hD (t : ℝ) : HasDerivAt E (t-1+Real.exp (-t)) t := by
    have hi := hasDerivAt_id t
    have hExp := (Real.hasDerivAt_exp (-t)).comp t hi.neg
    have hh := ((((hi.pow 2).div_const 2).sub hi).add (hasDerivAt_const t (1:ℝ))).sub hExp
    convert hh using 1 <;> simp <;> ring
  have hM : Monotone E := monotone_of_hasDerivAt_nonneg hD (fun t => by
    have h := Real.add_one_le_exp (-t)
    change 0 ≤ t-1+Real.exp (-t)
    linarith)
  have h := hM hx
  have e0 : E 0 = 0 := by simp [E]
  rw [e0] at h
  exact ⟨by linarith,by dsimp [E] at h; linarith⟩

#print axioms log_remainder
#print axioms exp_remainder

theorem independent_first_order (n : ℕ) (hn : 4 ≤ n) (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
    let B := (1-(1-s/(n:ℝ))^n)/s
    let P := (1-Real.exp (-s))/s + Real.exp (-s)*s/(2*(n:ℝ))
    |B-P| ≤ s^2/(2*(n:ℝ)^2) := by
  let N : ℝ := n
  let x := s/N
  let b := s^2/(2*N)
  let A := -N*Real.log (1-x)-s
  have hn4 : 4 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hn0 : 0 < N := by linarith
  have hx0 : 0 ≤ x := by positivity
  have hx4 : x ≤ 1/4 := (div_le_iff₀ hn0).mpr (by linarith)
  have hx1 : 0 < 1-x := by linarith
  have hfactor : 2 ≤ 3*(1-x) := by linarith
  have hx_eq : N*x=s := by dsimp [x]; field_simp <;> ring
  have hb_eq : N*(x^2/2)=b := by dsimp [b,x]; field_simp <;> ring
  have hlog := log_remainder x hx0 (by linarith)
  have hA_b : b ≤ A := by
    nlinarith only [mul_nonneg hn0.le hlog.1, hx_eq, hb_eq]
  have hE : A-b ≤ s^3/(2*N^2) := by
    have hlog' := hlog.2.trans (div_le_div_of_nonneg_left (pow_nonneg hx0 _) (by norm_num) hfactor)
    have hp := mul_le_mul_of_nonneg_left hlog' hn0.le
    have hx3 : N*(x^3/2) = s^3/(2*N^2) := by dsimp [x]; field_simp <;> ring
    nlinarith only [hp,hx_eq,hb_eq,hx3]
  have hb0 : 0 ≤ b := by positivity
  have hA0 : 0 ≤ A := hb0.trans hA_b
  have hsN : s ≤ N := by linarith
  have hsN1 : s/(2*N) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hEb : s^3/(2*N^2) ≤ b := by
    calc
      _ = b*(s/N) := by dsimp [b]; field_simp <;> ring
      _ ≤ b*1 := mul_le_mul_of_nonneg_left (by linarith) hb0
      _ = b := mul_one _
  have hAub : A ≤ s^2/N := by
    have hbb : 2*b=s^2/N := by dsimp [b]; ring
    linarith
  have hexp := exp_remainder A hA0
  -- The stronger lower side below uses A ≤ s²/N and s ≤ 1.
  have hAsqStrong : A^2/2 ≤ s^3/(2*N^2) := by
    have hh := pow_le_pow_left₀ hA0 hAub 2
    have hpow : (s^2/N)^2 ≤ s^3/N^2 := by
      rw [div_pow, ←pow_mul]
      exact div_le_div_of_nonneg_right (by norm_num; nlinarith only [mul_nonneg (pow_nonneg hs.le 3) (sub_nonneg.mpr hs')]) (sq_nonneg _)
    have hfinal := hh.trans hpow
    calc
      _ ≤ (s^3/N^2)/2 := div_le_div_of_nonneg_right hfinal (by norm_num)
      _ = _ := by ring
  have hD : |(1-Real.exp (-A))-b| ≤ s^3/(2*N^2) := by
    rw [abs_le]
    constructor <;> linarith only [hA_b,hE,hexp.1,hexp.2,hAsqStrong]
  have hExpLog : (1-x)^n = Real.exp (-s) * Real.exp (-A) := by
    rw [← Real.exp_add, show -s + -A = N*Real.log (1-x) by dsimp [A]; ring]
    change _ = Real.exp ((n:ℝ)*Real.log (1-x))
    rw [← Real.log_pow,Real.exp_log (pow_pos hx1 _)]
  have he0 := (Real.exp_pos (-s)).le
  have he1 : Real.exp (-s) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  change |(1-(1-x)^n)/s-((1-Real.exp (-s))/s+Real.exp (-s)*s/(2*N))| ≤ _
  rw [hExpLog]
  have hscale : (1-Real.exp (-s)*Real.exp (-A))/s -
      ((1-Real.exp (-s))/s+Real.exp (-s)*s/(2*N)) =
      (Real.exp (-s)/s)*((1-Real.exp (-A))-b) := by dsimp [b]; field_simp; ring
  rw [hscale, abs_mul, abs_of_nonneg (div_nonneg he0 hs.le)]
  calc
    _ ≤ (Real.exp (-s)/s)*(s^3/(2*N^2)) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ ≤ (1/s)*(s^3/(2*N^2)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he1 hs.le) (by positivity)
    _ = _ := by field_simp <;> ring
#print axioms independent_first_order

theorem parity_first_order (n : ℕ) (hn : 4 ≤ n) (s R : ℝ) (hs : 0 < s) (hs' : s ≤ 1)
    (hB : (1-(1-s/(n:ℝ))^n)/s ≤ R)
    (hR : R ≤ (1-(1-s/(n:ℝ))^n)/s+(s/(n:ℝ))^(n-1)/s) :
    |R-((1-Real.exp (-s))/s+Real.exp (-s)*s/(2*(n:ℝ)))| ≤ s^2/(n:ℝ)^2 := by
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hxp : 0 ≤ s/(n:ℝ) := by positivity
  have hxhalf : s/(n:ℝ) ≤ 1/2 := (div_le_iff₀ hn0).mpr (by linarith)
  have hx : s/(n:ℝ) ≤ 1 := by linarith
  have hc : (s/(n:ℝ))^(n-1)/s ≤ s^2/(2*(n:ℝ)^2) := by
    calc
      _ ≤ (s/(n:ℝ))^3/s := div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one hxp hx (by omega)) hs.le
      _ = (1/(n:ℝ))*(s^2/(n:ℝ)^2) := by field_simp <;> ring
      _ ≤ (1/2)*(s^2/(n:ℝ)^2) := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hn0).mpr (by linarith)) (by positivity)
      _ = _ := by ring
  have hh := independent_first_order n hn s hs hs'
  dsimp only at hh
  have hErr : s^2/(n:ℝ)^2 = 2*(s^2/(2*(n:ℝ)^2)) := by ring
  rw [hErr,abs_le]
  rw [abs_le] at hh
  have hp : 0 ≤ s^2/(2*(n:ℝ)^2) := by positivity
  constructor <;> linarith only [hh.1,hh.2,hp,hB,hR,hc]

#print axioms parity_first_order
end DimensionPoisson

namespace MathProofs.CorrelationGapAlmostIndependent
open MathProofs.CorrelationGapFinite (total)
open ParityBalance
noncomputable section

def SharpAt (n : ℕ) (s R : ℝ) : Prop :=
  ∀ r : ℝ, (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → total x = s →
    retentionHolds x r) ↔ r ≤ R

theorem exists_sharpAt_with_dimension_value (n : ℕ) (hn : 4 ≤ n) (s : ℝ)
    (hs : 0 < s) (hs' : s ≤ 1) : ∃ R, SharpAt n s R ∧ DimensionValue n s R := by
  rcases Nat.even_or_odd n with he | ho
  · refine ⟨ParityBalance.independentRetention n s+(s/(n:ℝ))^n/s, ?_, Or.inl ⟨he,rfl⟩⟩
    intro r
    rw [sharp_even_fixed_total n hn he s hs hs' r, ParityBalance.independentRetention, ←add_div, le_div_iff₀ hs]
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+1 := ⟨n-1, by omega⟩
    have hm : 4 ≤ m := by
      have hb : m ≠ 3 := by
        intro h
        subst m
        obtain ⟨k,hk⟩ := ho
        omega
      omega
    obtain ⟨t,ht,hroot,hsharp⟩ := sharp_odd_fixed_total m hm ho s hs hs'
    obtain ⟨t',ht',hroot',hmin⟩ := oddHit_has_unique_interior_minimum m (by omega) s hs hs'
    have hmono := oddSlope_strictMono m (by omega) s hs'
    have htI : t ∈ Set.Icc (s/((m:ℝ)+1)) s := ⟨ht.1.le, ht.2.le⟩
    have htI' : t' ∈ Set.Icc (s/((m:ℝ)+1)) s := ⟨ht'.1.le,ht'.2.le⟩
    have hsame : t=t' := hmono.injOn htI htI' (hroot.trans hroot'.symm)
    subst t'
    have htrial : s/((m:ℝ)+1) ∈ Set.Icc (s/((m:ℝ)+1)) s := ⟨le_rfl,ht.1.le.trans ht.2.le⟩
    have hle := (hmin _ htrial (ne_of_lt ht.1)).le
    refine ⟨oddHit m s t/s,?_,Or.inr ⟨m,t,rfl,hm,ho,ht,hle,rfl⟩⟩
    intro r
    rw [hsharp r,le_div_iff₀ hs]

theorem sharpAt_unique {n : ℕ} {s R R' : ℝ} (h : SharpAt n s R) (h' : SharpAt n s R') : R=R' :=
  le_antisymm ((h' R).mp ((h R).mpr le_rfl)) ((h R').mp ((h' R').mpr le_rfl))

theorem sharpAt_interlacing (n : ℕ) (hn : 4 ≤ n) (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1)
    (R R' : ℝ) (h : SharpAt n s R) (h' : SharpAt (n+1) s R') :
    ParityBalance.independentRetention (n+1) s < R' ∧ R' < ParityBalance.independentRetention n s ∧
      ParityBalance.independentRetention n s < R := by
  obtain ⟨v,hv,hvalue⟩ := exists_sharpAt_with_dimension_value n hn s hs hs'
  obtain ⟨v',hv',hvalue'⟩ := exists_sharpAt_with_dimension_value (n+1) (by omega) s hs hs'
  rw [sharpAt_unique h hv, sharpAt_unique h' hv']
  have h1 := dimension_value_bounds hn hs hs' hvalue
  have h2 := dimension_value_bounds (show 4 ≤ n+1 by omega) hs hs' hvalue'
  have h3 := independent_interlacing n hn hs hs'
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at h2
  exact ⟨h2.1,h2.2.trans_lt h3,h1.1⟩

theorem sharpAt_first_order (n : ℕ) (hn : 4 ≤ n) (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1)
    (R : ℝ) (h : SharpAt n s R) :
    |R-((1-Real.exp (-s))/s+Real.exp (-s)*s/(2*(n:ℝ)))| ≤ s^2/(n:ℝ)^2 := by
  obtain ⟨v,hv,hvalue⟩ := exists_sharpAt_with_dimension_value n hn s hs hs'
  rw [sharpAt_unique h hv]
  have hb := dimension_value_bounds hn hs hs' hvalue
  exact DimensionPoisson.parity_first_order n hn s v hs hs' hb.1.le hb.2

theorem sharpAt_odd_gain (m : ℕ) (hm : 4 ≤ m) (ho : Odd (m+1)) (s : ℝ)
    (hs : 0 < s) (hs' : s ≤ 1) (R : ℝ) (h : SharpAt (m+1) s R) :
    let a := s/((m : ℝ)+1)
    let q := 1-a
    let v := (a/q)^(m-1)
    let c := 1+((m-1 : ℕ) : ℝ)/s
    let b := 2*((m-1 : ℕ) : ℝ)/(((m : ℝ)+1)*q)
    let U := ((m : ℝ)/((m : ℝ)+1))*q^(m-1)*(v^2/2)
    U*(1-v*(c+2*b/3)) ≤ oddHit m s a-s*R ∧ oddHit m s a-s*R ≤ U := by
  obtain ⟨t,ht,hroot,hsharp⟩ := sharp_odd_fixed_total m hm ho s hs hs'
  obtain ⟨t',ht',hroot',hmin⟩ := oddHit_has_unique_interior_minimum m (by omega) s hs hs'
  have hmono := oddSlope_strictMono m (by omega) s hs'
  have htI : t ∈ Set.Icc (s/((m:ℝ)+1)) s := ⟨ht.1.le, ht.2.le⟩
  have htI' : t' ∈ Set.Icc (s/((m:ℝ)+1)) s := ⟨ht'.1.le,ht'.2.le⟩
  have hsame : t=t' := hmono.injOn htI htI' (hroot.trans hroot'.symm)
  subst t'
  have hcert : SharpAt (m+1) s (oddHit m s t/s) := fun r => (hsharp r).trans (le_div_iff₀ hs).symm
  have hactual : s*R = oddHit m s t := by rw [sharpAt_unique h hcert,mul_div_cancel₀ _ hs.ne']
  dsimp
  rw [hactual]
  apply OddGain.oddHit_quadratic_gain m hm s t hs hs' htI hroot
  intro u hu
  by_cases e : u=t
  · simpa [e]
  · exact (hmin u hu e).le

theorem odd_uniform_trial_value (m : ℕ) (hm : 4 ≤ m) (s : ℝ) :
    let a := s/((m:ℝ)+1)
    let q := 1-a
    oddHit m s a = 1-q^(m+1)+q*a^m := by
  let mR : ℝ := m
  have hmR : 0 < mR := by dsimp [mR]; exact_mod_cast (show 0 < m by omega)
  have hmR1 : 0 < mR+1 := by linarith
  let a := s/(mR+1)
  have same : (s-a)/mR=a := by dsimp [a]; field_simp; ring
  change a+(1-a)*(1-(1-(s-a)/mR)^m+((s-a)/mR)^m) = 1-(1-a)^(m+1)+(1-a)*a^m
  rw [same,pow_succ]
  ring

#print axioms odd_uniform_trial_value
#print axioms exists_sharpAt_with_dimension_value
#print axioms sharpAt_unique
#print axioms sharpAt_interlacing
#print axioms sharpAt_first_order
#print axioms sharpAt_odd_gain
end
end MathProofs.CorrelationGapAlmostIndependent
