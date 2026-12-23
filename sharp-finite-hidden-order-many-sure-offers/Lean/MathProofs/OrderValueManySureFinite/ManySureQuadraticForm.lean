import MathProofs.OrderValueManySureFinite.ManySureEndpointReduction
namespace ManySure
open Finset
open scoped BigOperators
noncomputable section

def E (n : ℕ) : ℝ := ((n:ℝ)*((n:ℝ)-1))/(2*((n:ℝ)+1))
def T (m n : ℕ) : ℝ := (m:ℝ)*α n-E n

theorem E_zero : E 0=0 := by norm_num [E]
theorem E_nonneg (n : ℕ) : 0≤E n := by
  cases n with
  | zero=>norm_num [E]
  | succ n=>
    unfold E;push_cast
    apply div_nonneg
    · apply mul_nonneg (by positivity);linarith [show 0≤(n:ℝ) by positivity]
    · positivity
theorem T_nonneg (m n : ℕ) (h : n≤m) : 0≤T m n := by
  unfold T α E
  have H : (n:ℝ)≤m := by exact_mod_cast h
  have H0 : 0≤(n:ℝ) := by positivity
  have M : 0≤(m:ℝ) := by positivity
  have P : 0<(n:ℝ)+1 := by positivity
  have F : (m:ℝ)*((n:ℝ)/((n:ℝ)+1))-((n:ℝ)*((n:ℝ)-1))/(2*((n:ℝ)+1)) =
      (n:ℝ)*(2*(m:ℝ)-(n:ℝ)+1)/(2*((n:ℝ)+1)) := by field_simp [P.ne'];ring
  rw [F];apply div_nonneg
  · apply mul_nonneg H0;linarith
  · positivity

theorem weighted_alpha_sum (r : ℕ) : ∑ j∈range r,weight j*α (j+1) = (∑ j∈range r,weight j)-(r:ℝ) := by
  induction r with
  | zero=>simp
  | succ r ih=>
    rw [sum_range_succ,sum_range_succ,ih,α_succ]
    have w := (weight_pos r).ne'
    field_simp [w]
    unfold weight
    push_cast
    <;> ring

theorem sum_hinge_dif (m n : ℕ) (hn : n≤m) (d : ℝ) (hd : 0≤d) :
    (∑ j∈range m,weight j*max 0 (d*(α n-α (j+1))))=d*E n := by
  cases n with
  | zero =>
    rw [E_zero,mul_zero]
    apply sum_eq_zero
    intro j hj
    have H : d*(α 0-α (j+1))≤0 := mul_nonpos_of_nonneg_of_nonpos hd
      (sub_nonpos.mpr (α_mono (Nat.zero_le _)))
    rw [max_eq_left H,mul_zero]
  | succ r =>
    have hr : r≤m := by omega
    have H : (∑ j∈range m,weight j*max 0 (d*(α (r+1)-α (j+1)))) =
        ∑ j∈range r,weight j*(d*(α (r+1)-α (j+1))) := by
      calc
        _ = ∑ j∈range r,weight j*max 0 (d*(α (r+1)-α (j+1))) := by
          symm
          apply sum_subset (range_mono hr)
          intro j hj hnot
          have h : r≤j := Nat.le_of_not_gt (fun z=>hnot (mem_range.mpr z))
          rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr (α_mono (Nat.succ_le_succ h)))),mul_zero]
        _ = _ := by
          apply sum_congr rfl
          intro j hj
          rw [max_eq_right (mul_nonneg hd (sub_nonneg.mpr (α_mono (Nat.succ_le_succ (Nat.le_of_lt (mem_range.mp hj))))))]
    change (∑ j∈range m,weight j*max 0 (d*(α (r+1)-α (j+1))))=d*E (r+1)
    rw [H]
    have L : (∑ j∈range r,weight j*(d*(α (r+1)-α (j+1)))) =
        d*(α (r+1)*(∑ j∈range r,weight j) - ∑ j∈range r,weight j*α (j+1)) := by
      calc
        _ = ∑ j∈range r,d*(α (r+1)*weight j-weight j*α (j+1)) := by
          apply sum_congr rfl;intro j hj;ring
        _ = _ := by rw [←mul_sum,sum_sub_distrib,←mul_sum]
    rw [L,weighted_alpha_sum,sum_weight]
    unfold E α
    push_cast
    field_simp
    <;> ring

theorem raw_bp_exact (l : ℕ) (y : ℝ) (hy : 0≤y) :
    bp l y=(1-bp l y)*y*α l := by
  unfold bp
  field_simp [(bp_posden l y hy).ne']
  <;> ring

theorem raw_diff_identity (j r : ℕ) (x y : ℝ) :
    hingeRaw j x y-hingeRaw r x y=((1-x)*y)*(α (r+1)-α (j+1)) := by
  unfold hingeRaw;rw [α_succ,α_succ];ring

theorem raw_bp_identity (j l : ℕ) (y : ℝ) (hy : 0≤y) :
    hingeRaw j (bp l y) y=((1-bp l y)*y)*(α l-α (j+1)) := by
  unfold hingeRaw
  rw [←α_succ]
  nlinarith only [raw_bp_exact l y hy]

theorem sum_raw_dif (m r : ℕ) (hr : r<m) (x y : ℝ) (hx : x≤1) (hy : 0≤y) :
    (∑ j∈range m,weight j*max 0 (hingeRaw j x y-hingeRaw r x y))=((1-x)*y)*E (r+1) := by
  simpa only [raw_diff_identity] using sum_hinge_dif m (r+1) (Nat.succ_le_of_lt hr) ((1-x)*y) (mul_nonneg (sub_nonneg.mpr hx) hy)

theorem sum_raw_bp (m l : ℕ) (hl : l≤m) (y : ℝ) (hy : 0≤y) (hy1 : y≤1) :
    (∑ j∈range m,weight j*max 0 (hingeRaw j (bp l y) y))=((1-bp l y)*y)*E l := by
  have H : bp l y≤1 := (bp_le_y l y hy).trans hy1
  simpa only [raw_bp_identity _ _ _ hy] using sum_hinge_dif m l hl ((1-bp l y)*y) (mul_nonneg (sub_nonneg.mpr H) hy)

theorem diag_num (m r : ℕ) (hr : r<m) (y : ℝ) (hy0 : 0≤y) (hy1 : y≤1) :
    num m y y (hinge r y y) (hinge r y y)=2*T m (r+1)*y*(1-y) := by
  have h : hinge r y y=hingeRaw r y y := max_eq_right (hingeRaw_right_nonneg r y y hy0 le_rfl hy1)
  unfold num
  rw [h]
  simp only [mul_add,sum_add_distrib]
  rw [sum_raw_dif m r hr y y hy1 hy0]
  unfold T hingeRaw
  rw [α_succ]
  ring

theorem diag_denom (m r : ℕ) (y : ℝ) (hy0 : 0≤y) (hy1 : y≤1) :
    denom m y y (hinge r y y) (hinge r y y)=
      (m:ℝ)+2+(2*((m:ℝ)+1)-(m:ℝ)*α (r+1))*y+(m:ℝ)*α (r+1)*y^2 := by
  have h : hinge r y y=hingeRaw r y y := max_eq_right (hingeRaw_right_nonneg r y y hy0 le_rfl hy1)
  unfold denom;rw [h];unfold hingeRaw;rw [α_succ];ring

theorem bp_num (m r l : ℕ) (hr : r<m) (hl : l≤r+1) (y : ℝ) (hy0 : 0≤y) (hy1 : y≤1) :
    (1+α l*y)*num m (bp l y) y (hinge r (bp l y) y) (hinge r y (bp l y))=
        y*(T m l+α l*T m (r+1)*(1-y)) := by
  have x0:=bp_nonneg l y hy0
  have xy:=bp_le_y l y hy0
  have a : hinge r (bp l y) y=0 := max_eq_left ((hingeRaw_nonpos_iff r (bp l y) y hy0).2 (bp_mono y hy0 hl))
  have b : hinge r y (bp l y)=hingeRaw r y (bp l y) := max_eq_right (hingeRaw_right_nonneg r _ _ x0 xy hy1)
  unfold num
  rw [a,b]
  simp only [sub_zero,mul_add,sum_add_distrib]
  rw [sum_raw_bp m l (hl.trans (Nat.succ_le_of_lt hr)) y hy0 hy1,sum_raw_dif m r hr y (bp l y) hy1 x0]
  unfold T hingeRaw bp
  rw [←α_succ]
  field_simp [(bp_posden l y hy0).ne']
  <;> ring

theorem bp_denom (m r l : ℕ) (hl : l≤r+1) (y : ℝ) (hy0 : 0≤y) (hy1 : y≤1) :
    (1+α l*y)*denom m (bp l y) y (hinge r (bp l y) y) (hinge r y (bp l y))=
      (m:ℝ)+2+(((m:ℝ)+1)+α l*((m:ℝ)+2)+α l*((m:ℝ)+2-(m:ℝ)*α (r+1))/2)*y+
        α l*((m:ℝ)+1+(m:ℝ)*α (r+1)/2)*y^2 := by
  have a : hinge r (bp l y) y=0 := max_eq_left ((hingeRaw_nonpos_iff r (bp l y) y hy0).2 (bp_mono y hy0 hl))
  have b : hinge r y (bp l y)=hingeRaw r y (bp l y) := max_eq_right (hingeRaw_right_nonneg r _ _ (bp_nonneg l y hy0) (bp_le_y l y hy0) hy1)
  unfold denom
  rw [a,b]
  unfold hingeRaw bp
  rw [←α_succ]
  field_simp [(bp_posden l y hy0).ne']
  <;> ring

#print axioms diag_num
#print axioms diag_denom
#print axioms bp_num
#print axioms bp_denom
end
end ManySure
