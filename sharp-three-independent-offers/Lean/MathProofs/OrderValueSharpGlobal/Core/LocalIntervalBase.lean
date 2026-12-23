import MathProofs.OrderValueTighterCertificate
namespace OrderValue

/-- Optimizing the deficit shared by the slope and tail bounds. -/
theorem two_line_deficit_balance {d e t q B E J : ℝ}
    (ht : 0 < t) (hq : 0 < q) (he : 0 ≤ e) (hd : e*t ≤ d)
    (h₁ : J ≤ d * ((B-E)/q)) (h₂ : J ≤ d * (E/t)) :
    J - e*E ≤ (d-e*t)*B/(q+t) := by
  have hqt : 0 < q+t := add_pos hq ht
  rcases le_total ((q+t)*E) (t*B) with h | h
  · have H : E/t ≤ B/(q+t) := by
      apply (div_le_div_iff₀ ht hqt).2
      linarith only [h]
    calc
      J-e*E ≤ (d-e*t)*(E/t) := by
        have hh : (d-e*t)*(E/t) = d*(E/t)-e*E := by field_simp; ring
        rw [hh]; linarith
      _ ≤ (d-e*t)*(B/(q+t)) := mul_le_mul_of_nonneg_left H (sub_nonneg.mpr hd)
      _ = (d-e*t)*B/(q+t) := by ring
  · have hE : t*B/(q+t) ≤ E := by
      apply (div_le_iff₀ hqt).2
      linarith only [h]
    have d0 : 0 ≤ d := (mul_nonneg he ht.le).trans hd
    have hm : 0 ≤ d/q+e := add_nonneg (div_nonneg d0 hq.le) he
    have HH := mul_le_mul_of_nonneg_left hE hm
    have hl : J - e*E ≤ d*B/q-(d/q+e)*E := by
      rw [show d*B/q-(d/q+e)*E = d*((B-E)/q)-e*E by ring]
      linarith
    calc
      J-e*E ≤ d*B/q-(d/q+e)*E := hl
      _ ≤ d*B/q-(d/q+e)*(t*B/(q+t)) := sub_le_sub_left HH _
      _ = (d-e*t)*B/(q+t) := by
        field_simp
        <;> ring

/-- At zero cap deficits the balanced envelope is an exact negative square. -/
theorem sharp_zero_deficit_square {k a : ℝ} (hk : 0 < 16-9*k)
    (hkid : (8-k)^2 = 24*k*(16-9*k)) (ha : a < 2) :
    (9*a^2*k - 16*a^2 - 2*a*k + 16*a - 24*k)/(4*(2-a)) ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
  have hx : 0 ≤ ((16-9*k)*a-(8-k))^2 := sq_nonneg _
  have hEq : (16-9*k)*(9*a^2*k - 16*a^2 - 2*a*k + 16*a - 24*k) =
      -((16-9*k)*a-(8-k))^2 := by
    linear_combination hkid
  have hNeg : (16-9*k)*(9*a^2*k - 16*a^2 - 2*a*k + 16*a - 24*k) ≤ 0 := by
    rw [hEq]
    linarith
  exact nonpos_of_mul_nonpos_right hNeg hk

#print axioms two_line_deficit_balance
#print axioms sharp_zero_deficit_square

/-- The sharp candidate's algebraic deficit constant gives a nonpositive envelope. -/
theorem candidate_zero_deficit (a : ℝ) (ha : a < 2) :
    let k := (200 - 16 * Real.sqrt 102) / 217
    (9*a^2*k - 16*a^2 - 2*a*k + 16*a - 24*k)/(4*(2-a)) ≤ 0 := by
  have hs : (Real.sqrt (102 : ℝ))^2 = 102 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg (102 : ℝ)
  dsimp
  apply sharp_zero_deficit_square _ _ ha
  · linarith
  · linear_combination (256 / 217 : ℝ) * hs

theorem candidate_k_eq :
    4 * (1 - ((267 + 4 * Real.sqrt 102) / 321)) /
      ((267 + 4 * Real.sqrt 102) / 321) =
      (200 - 16 * Real.sqrt 102) / 217 := by
  have hs : (Real.sqrt (102 : ℝ))^2 = 102 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg (102 : ℝ)
  have hn : (267 + 4 * Real.sqrt 102 : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination 64 * hs

#print axioms candidate_zero_deficit
#print axioms candidate_k_eq

/-- Balancing the two active bounds eliminates the intermediate mean at zero deficit. -/
theorem baseline_blend_identity {a b k : ℝ} (ha : a < 2) (hk : 0 ≤ k) :
    let A := (a - k/2*(a/2))/(1-a+a/2)
    let base := A*(b-a)-k*(2+a+a/2)
    let w := 1 - A/(2+k)
    w*(base+a-k) + (1-w)*(base+2*(1-b)-k*(b+a/2)) =
      (9*a^2*k - 16*a^2 - 2*a*k + 16*a - 24*k)/(4*(2-a)) := by
  have h1 : (1-a+a/2 : ℝ) ≠ 0 := by linarith
  have h2 : (2+k : ℝ) ≠ 0 := by linarith
  have h3 : (2-a : ℝ) ≠ 0 := by linarith
  have hc (A : ℝ) :
      let base := A*(b-a)-k*(2+a+a/2)
      let w := 1 - A/(2+k)
      w*(base+a-k) + (1-w)*(base+2*(1-b)-k*(b+a/2)) =
        A*(1-3*a/2) + a - k*(3+3*a/2) := by
    dsimp
    field_simp [h2]
    ring
  dsimp
  rw [hc]
  field_simp [h1, h3]
  ring_nf
  field_simp [show (16-a*8 : ℝ) ≠ 0 by linarith]
  ring

theorem blend_upper {J F₁ F₂ w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (h₁ : J ≤ F₁) (h₂ : J ≤ F₂) : J ≤ w*F₁ + (1-w)*F₂ := by
  have h₁' := mul_le_mul_of_nonneg_left h₁ hw
  have h₂' := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hw')
  linarith

#print axioms baseline_blend_identity
#print axioms blend_upper

/-- A change equal to the step multiplied by a slope, also valid for a zero step. -/
def StepSlope (h x y d : ℝ) : Prop := y - x = h*d

theorem StepSlope.add {h x y d X Y D : ℝ}
    (p : StepSlope h x y d) (q : StepSlope h X Y D) :
    StepSlope h (x+X) (y+Y) (d+D) := by
  unfold StepSlope at *
  linear_combination p + q

theorem StepSlope.neg {h x y d : ℝ} (p : StepSlope h x y d) :
    StepSlope h (-x) (-y) (-d) := by
  unfold StepSlope at *
  linear_combination -p

theorem StepSlope.mul {h x y d X Y D : ℝ}
    (p : StepSlope h x y d) (q : StepSlope h X Y D) :
    StepSlope h (x*X) (y*Y) (y*D+d*X) := by
  unfold StepSlope at *
  linear_combination X*p + y*q

theorem StepSlope.inv {h x y d : ℝ} (p : StepSlope h x y d)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    StepSlope h x⁻¹ y⁻¹ (-d*x⁻¹*y⁻¹) := by
  unfold StepSlope at *
  field_simp
  linear_combination (-x*y)*p

theorem StepSlope.nonincrease {h x y d : ℝ} (p : StepSlope h x y d)
    (hh : 0 ≤ h) (hd : d ≤ 0) : y ≤ x :=
  sub_nonpos.mp (p.trans_le (mul_nonpos_of_nonneg_of_nonpos hh hd))

#print axioms StepSlope.add
#print axioms StepSlope.neg
#print axioms StepSlope.mul
#print axioms StepSlope.inv
#print axioms StepSlope.nonincrease

theorem candidate_k_interval :
    let k := (200 - 16 * Real.sqrt 102) / 217
    (1769950275 : ℝ)/10000000000 ≤ k ∧ k ≤ (1769950277 : ℝ)/10000000000 := by
  let s := Real.sqrt (102 : ℝ)
  let lo : ℝ := (200 - 217 * ((1769950277 : ℝ)/10000000000))/16
  let hi : ℝ := (200 - 217 * ((1769950275 : ℝ)/10000000000))/16
  have hs : s^2 = 102 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hl0 : 0 ≤ lo := by norm_num [lo]
  have hh0 : 0 ≤ hi := by norm_num [hi]
  have hls : lo^2 < 102 := by norm_num [lo]
  have hhs : 102 < hi^2 := by norm_num [hi]
  have hl : lo ≤ s := by
    by_contra! hn
    have H := mul_nonneg (sub_nonneg.mpr hn.le) (add_nonneg hl0 hs0)
    nlinarith only [H, hs, hls]
  have hh : s ≤ hi := by
    by_contra! hn
    have H := mul_nonneg (sub_nonneg.mpr hn.le) (add_nonneg hs0 hh0)
    nlinarith only [H, hs, hhs]
  change _ ≤ (200-16*s)/217 ∧ (200-16*s)/217 ≤ _
  dsimp [lo] at hl
  dsimp [hi] at hh
  constructor <;> linarith
#print axioms candidate_k_interval
def InBounds (l u x : ℝ) : Prop := l ≤ x ∧ x ≤ u

theorem InBounds.add {l u L U x y : ℝ} (hx : InBounds l u x) (hy : InBounds L U y) :
    InBounds (l+L) (u+U) (x+y) :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem InBounds.neg {l u x : ℝ} (hx : InBounds l u x) : InBounds (-u) (-l) (-x) :=
  ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem InBounds.widen {l u L U x : ℝ} (hx : InBounds l u x) (hl : L ≤ l) (hu : u ≤ U) :
    InBounds L U x := ⟨hl.trans hx.1, hx.2.trans hu⟩

theorem InBounds.meet {l u L U x : ℝ} (hx : InBounds l u x) (hy : InBounds L U x) :
    InBounds (max l L) (min u U) x := ⟨max_le hx.1 hy.1, le_min hx.2 hy.2⟩

theorem InBounds.mul_left {l u L U x y : ℝ} (hx : InBounds l u x)
    (h₀ : InBounds L U (l*y)) (h₁ : InBounds L U (u*y)) :
    InBounds L U (x*y) := by
  rcases le_total 0 y with hp | hn
  · exact ⟨h₀.1.trans (mul_le_mul_of_nonneg_right hx.1 hp),
      (mul_le_mul_of_nonneg_right hx.2 hp).trans h₁.2⟩
  · exact ⟨h₁.1.trans (mul_le_mul_of_nonpos_right hx.2 hn),
      (mul_le_mul_of_nonpos_right hx.1 hn).trans h₀.2⟩

theorem InBounds.mul {l u L U lo hi x y : ℝ}
    (hx : InBounds l u x) (hy : InBounds L U y)
    (h00 : InBounds lo hi (l*L)) (h01 : InBounds lo hi (l*U))
    (h10 : InBounds lo hi (u*L)) (h11 : InBounds lo hi (u*U)) :
    InBounds lo hi (x*y) := by
  apply hx.mul_left
  · simpa only [mul_comm] using hy.mul_left
      (show InBounds lo hi (L*l) by rwa [mul_comm])
      (show InBounds lo hi (U*l) by rwa [mul_comm])
  · simpa only [mul_comm] using hy.mul_left
      (show InBounds lo hi (L*u) by rwa [mul_comm])
      (show InBounds lo hi (U*u) by rwa [mul_comm])

theorem InBounds.inv {l u x : ℝ} (hx : InBounds l u x) (hl : 0 < l) :
    InBounds u⁻¹ l⁻¹ x⁻¹ := by
  refine ⟨?_, ?_⟩
  · simpa only [one_div] using one_div_le_one_div_of_le (hl.trans_le hx.1) hx.2
  · simpa only [one_div] using one_div_le_one_div_of_le hl hx.1

#print axioms InBounds.mul
#print axioms InBounds.inv
#print axioms InBounds.meet

/-- Slope and endpoint constraints can be certified as independent intervals. -/
structure SlopeIn (h x y ll lu rl ru dl du : ℝ) : Prop where
  l : InBounds ll lu x
  r : InBounds rl ru y
  d : ∃ d, InBounds dl du d ∧ StepSlope h x y d

theorem SlopeIn.nonincrease {h x y ll lu rl ru dl du : ℝ}
    (H : SlopeIn h x y ll lu rl ru dl du) (hh : 0 ≤ h) (hu : du ≤ 0) : y ≤ x := by
  obtain ⟨d, hd, hs⟩ := H.d
  exact hs.nonincrease hh (hd.2.trans hu)

/-- Refined slope bounds may use either product decomposition, or intersect both. -/
theorem StepSlope.mul_alt {h x y d X Y D : ℝ}
    (p : StepSlope h x y d) (q : StepSlope h X Y D) :
    StepSlope h (x*X) (y*Y) (x*D+d*Y) := by
  unfold StepSlope at *
  linear_combination Y*p + x*q

theorem slope_mul_enclosure {h x y d X Y D ll lu rl ru : ℝ}
    (p : StepSlope h x y d) (q : StepSlope h X Y D)
    (hl : InBounds ll lu (y*D+d*X)) (hr : InBounds rl ru (x*D+d*Y)) :
    ∃ v, InBounds (max ll rl) (min lu ru) v ∧ StepSlope h (x*X) (y*Y) v := by
  refine ⟨y*D+d*X, ?_, p.mul q⟩
  have e : y*D+d*X = x*D+d*Y := by
    unfold StepSlope at *
    linear_combination D*p - d*q
  exact hl.meet (e ▸ hr)

#print axioms SlopeIn.nonincrease
#print axioms slope_mul_enclosure

noncomputable def replayExpr (a b k p w y z d : ℝ) : ℝ := (((1+(-(((a+(-((k*a)*(4 : ℝ)⁻¹)))*(((1+(-a))+(a*(2 : ℝ)⁻¹)) : ℝ)⁻¹)*((k+2) : ℝ)⁻¹)))*(((((((((a+(-p))+(-z))+(-((((k*(1+(-((p+(-((b*p)+w)))*((1+(-b)) : ℝ)⁻¹))))*(2 : ℝ)⁻¹)+(-((p+(-((b*p)+w)))*((1+(-b)) : ℝ)⁻¹)))*(((a+(-p))+z)*(2 : ℝ)⁻¹))))*((b+(-a))+y))*(((1+(-a))+(((a+(-p))+z)*(2 : ℝ)⁻¹)) : ℝ)⁻¹)+(-(k*(((a+2)+(-p))+(((a+(-p))+z)*(2 : ℝ)⁻¹)))))+(-((((k*(1+(-((p+(-((b*p)+w)))*((1+(-b)) : ℝ)⁻¹))))*(2 : ℝ)⁻¹)+(-((p+(-((b*p)+w)))*((1+(-b)) : ℝ)⁻¹)))*(((b*z)*(a : ℝ)⁻¹)+d))))+((((a+(-y))+(-((b*p)+w)))*(((b+(-a))+z)+(-(((b*z)*(a : ℝ)⁻¹)+d))))*((b+(-a)) : ℝ)⁻¹))+(-k)))+((1+(-(1+(-(((a+(-((k*a)*(4 : ℝ)⁻¹)))*(((1+(-a))+(a*(2 : ℝ)⁻¹)) : ℝ)⁻¹)*((k+2) : ℝ)⁻¹)))))*(((((((((a+(-p))+(-z))+(-((((k*(1+(-((p+(-((b*p)+w)))*((1+(-b)) : ℝ)⁻¹))))*(2 : ℝ)⁻¹)+(-((p+(-((b*p)+w)))*((1+(-b)) : ℝ)⁻¹)))*(((a+(-p))+z)*(2 : ℝ)⁻¹))))*((b+(-a))+y))*(((1+(-a))+(((a+(-p))+z)*(2 : ℝ)⁻¹)) : ℝ)⁻¹)+(-(k*(((a+2)+(-p))+(((a+(-p))+z)*(2 : ℝ)⁻¹)))))+(-((((k*(1+(-((p+(-((b*p)+w)))*((1+(-b)) : ℝ)⁻¹))))*(2 : ℝ)⁻¹)+(-((p+(-((b*p)+w)))*((1+(-b)) : ℝ)⁻¹)))*(((b*z)*(a : ℝ)⁻¹)+d))))+((((a+(-y))+(-((b*p)+w)))*((1+(-b))+(((b*z)*(a : ℝ)⁻¹)+d)))*((((a+y)+(-((b*p)+w)))*(2 : ℝ)⁻¹) : ℝ)⁻¹))+(-(k*(b+(((a+y)+(-((b*p)+w)))*(2 : ℝ)⁻¹)))))))
end OrderValue
