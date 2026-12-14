import MathProofs.SequentialDyadicNearZero

namespace MathProofs.SequentialRobustLearning.DyadicBox
set_option maxHeartbeats 1400000

theorem hull_carries_left {A B : DyadicBox} {x : ℝ} (h : A.Holds x) :
    (A.hull B).Holds x := by
  unfold Holds lower upper hull at *
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast min_le_left A.lo B.lo) scaleR_pos.le).trans h.1,
    h.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left A.hi B.hi) scaleR_pos.le)⟩

theorem hull_carries_right {A B : DyadicBox} {x : ℝ} (h : B.Holds x) :
    (A.hull B).Holds x := by
  unfold Holds lower upper hull at *
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast min_le_right A.lo B.lo) scaleR_pos.le).trans h.1,
    h.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right A.hi B.hi) scaleR_pos.le)⟩

def quadraticBernstein (A B C X : DyadicBox) : DyadicBox :=
  let L := point X.lo
  let H := point X.hi
  let K₀ := (A.mul L.squareBox).add ((B.mul L).add C)
  let K₁ := (A.mul (L.mul H)).add ((B.mul ((L.add H).divInt 2)).add C)
  let K₂ := (A.mul H.squareBox).add ((B.mul H).add C)
  (K₀.hull K₁).hull K₂

private theorem holds_quadraticBernstein_combine {Q : DyadicBox} {q₀ q₁ q₂ t : ℝ}
    (h₀ : Q.Holds q₀) (h₁ : Q.Holds q₁) (h₂ : Q.Holds q₂) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Q.Holds ((1-t)^2*q₀+2*t*(1-t)*q₁+t^2*q₂) := by
  have w₀ : 0 ≤ (1-t)^2 := sq_nonneg _
  have w₁ : 0 ≤ 2*t*(1-t) := mul_nonneg (mul_nonneg (by norm_num) ht) (sub_nonneg.mpr ht')
  have w₂ : 0 ≤ t^2 := sq_nonneg _
  have hs (x : ℝ) : (1-t)^2*x+2*t*(1-t)*x+t^2*x=x := by ring
  constructor
  · rw [←hs Q.lower]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀.1 w₀) (mul_le_mul_of_nonneg_left h₁.1 w₁))
      (mul_le_mul_of_nonneg_left h₂.1 w₂)
  · rw [←hs Q.upper]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀.2 w₀) (mul_le_mul_of_nonneg_left h₁.2 w₁))
      (mul_le_mul_of_nonneg_left h₂.2 w₂)

theorem quadraticBernstein_sound {A B C X : DyadicBox} {a b c x : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hc : C.Holds c) (hx : X.Holds x) :
    (quadraticBernstein A B C X).Holds (a*x^2+b*x+c) := by
  let l := X.lower
  let h := X.upper
  let L := point X.lo
  let H := point X.hi
  let K₀ := (A.mul L.squareBox).add ((B.mul L).add C)
  let K₁ := (A.mul (L.mul H)).add ((B.mul ((L.add H).divInt 2)).add C)
  let K₂ := (A.mul H.squareBox).add ((B.mul H).add C)
  let Q := (K₀.hull K₁).hull K₂
  have hl : L.Holds l := holds_point _
  have hh : H.Holds h := holds_point _
  have h₀ : Q.Holds (a*l^2+(b*l+c)) := hull_carries_left (hull_carries_left
    (holds_add (holds_mul ha (holds_squareBox hl)) (holds_add (holds_mul hb hl) hc)))
  have h₁ : Q.Holds (a*(l*h)+(b*((l+h)/2)+c)) := hull_carries_left (hull_carries_right
    (holds_add (holds_mul ha (holds_mul hl hh))
      (holds_add (holds_mul hb (holds_divInt (holds_add hl hh) (d:=2) (by decide))) hc)))
  have h₂ : Q.Holds (a*h^2+(b*h+c)) := hull_carries_right
    (holds_add (holds_mul ha (holds_squareBox hh)) (holds_add (holds_mul hb hh) hc))
  change Q.Holds _
  have hLH : l ≤ h := hx.1.trans hx.2
  rcases eq_or_lt_of_le hLH with he | he
  · have hx0 : x=l := le_antisymm (hx.2.trans_eq he.symm) hx.1
    simpa only [hx0,add_assoc] using h₀
  let t := (x-l)/(h-l)
  have hpos : 0 < h-l := sub_pos.mpr he
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hpos.le
  have ht' : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hx.2 _)
  have hx' : x=(1-t)*l+t*h := by
    dsimp [t]
    field_simp [hpos.ne'] <;> ring
  convert holds_quadraticBernstein_combine h₀ h₁ h₂ ht ht' using 1
  conv_lhs => rw [hx']
  ring

#print axioms quadraticBernstein_sound
end MathProofs.SequentialRobustLearning.DyadicBox
