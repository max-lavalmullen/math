import MathProofs.OrderValueBoundedExactPanel

namespace OrderValue
noncomputable section

/-- Replacing an interior atom by a mixture at adjacent panel knots
preserves each evaluation whose hinge is outside the intervening interval. -/
theorem hinge_adjacent_interpolation
    (a b x t : ℝ) (hab : a<b) (hax : a≤x) (hxb : x≤b)
    (outside : t≤a ∨ b≤t) :
    max x t = ((b-x)/(b-a))*max a t + ((x-a)/(b-a))*max b t := by
  have h : b-a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  rcases outside with ht | ht
  · rw [max_eq_left (ht.trans hax),max_eq_left ht,max_eq_left (ht.trans (le_of_lt hab))]
    field_simp
    ring
  · rw [max_eq_right (hxb.trans ht),max_eq_right ((le_of_lt hab).trans ht),max_eq_right ht]
    field_simp
    ring

/-- Conversely, pooling adjacent atoms into one conditional-mean atom
preserves all outside hinges, with no division by zero required. -/
theorem hinge_adjacent_pool
    (a b t w v : ℝ) (hab : a≤b) (hw : 0≤w) (hv : 0≤v)
    (outside : t≤a ∨ b≤t) :
    (w+v)*max ((w*a+v*b)/(w+v)) t = w*max a t+v*max b t := by
  rcases eq_or_lt_of_le (add_nonneg hw hv) with h0 | hp
  · have hw0 : w=0 := by linarith
    have hv0 : v=0 := by linarith
    simp [hw0,hv0]
  have hm1 : a≤(w*a+v*b)/(w+v) := by
    apply (le_div_iff₀ hp).2
    nlinarith [mul_nonneg hv (sub_nonneg.mpr hab)]
  have hm2 : (w*a+v*b)/(w+v)≤b := by
    apply (div_le_iff₀ hp).2
    nlinarith [mul_nonneg hw (sub_nonneg.mpr hab)]
  rcases outside with ht | ht
  · rw [max_eq_left (ht.trans hm1),max_eq_left ht,max_eq_left (ht.trans hab)]
    field_simp
  · rw [max_eq_right (hm2.trans ht),max_eq_right (hab.trans ht),max_eq_right ht]
    ring

/-- Simultaneously pool any finite list of adjacent pairs.
The result preserves all thresholds that are outside every paired interval. -/
theorem hinge_pair_array_pool {n : ℕ}
    (a b w v : Fin n → ℝ) (ha : ∀ i, 0≤a i) (hab : ∀ i, a i≤b i)
    (hw : ∀ i, 0≤w i) (hv : ∀ i, 0≤v i)
    (mass : ∑ i, (w i+v i) = 1) :
    ∃ X : Law n, ∀ t : ℝ,
      (∀ i, t≤a i ∨ b i≤t) →
      stop X t = ∑ i, (w i*max (a i) t+v i*max (b i) t) := by
  let z (i : Fin n) := (w i*a i+v i*b i)/(w i+v i)
  let X : Law n := ⟨fun i => w i+v i,z,fun i => add_nonneg (hw i) (hv i),
    fun i => div_nonneg
      (add_nonneg (mul_nonneg (hw i) (ha i)) (mul_nonneg (hv i) ((ha i).trans (hab i))))
      (add_nonneg (hw i) (hv i)),mass⟩
  refine ⟨X,fun t hs => Finset.sum_congr rfl (fun i _ => ?_)⟩
  exact hinge_adjacent_pool _ _ _ _ _ (hab i) (hw i) (hv i) (hs i)

#print axioms hinge_pair_array_pool
#print axioms hinge_adjacent_interpolation
#print axioms hinge_adjacent_pool
end
end OrderValue
