import MathProofs.OrderValueDyadicSound

namespace OrderValueDyadic
noncomputable section

-- Upper bounding (a-b)/(a+b) on the positive half of a rectangle:
-- the ratio increases with a and decreases with b.
lemma deficit_one_side (a b A B : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A) (hB : B ≤ b) (_hB0 : 0 ≤ B)
    (hw : b ≤ a) (hden : 0 < A+B) :
    a-b ≤ (max 0 (A-B)/(A+B))*(a+b) := by
  have bA : B ≤ A := hB.trans (hw.trans hA)
  rw [max_eq_right (sub_nonneg.mpr bA), div_mul_eq_mul_div]
  apply (le_div_iff₀ hden).mpr
  have hbA := mul_le_mul_of_nonneg_right hA hb
  have hBa := mul_le_mul_of_nonneg_left hB ha
  have h := calc
    a * B ≤ a * b := hBa
    _ = b * a := mul_comm _ _
    _ ≤ b * A := by simpa only [mul_comm b] using hbA
  nlinarith only [h]

def deficitFrac (A B : ℝ) : ℝ :=
  if 0 < A+B then max 0 (A-B)/(A+B) else 1

lemma deficitFrac_nonneg (A B : ℝ) : 0 ≤ deficitFrac A B := by
  unfold deficitFrac
  split_ifs with h
  · exact div_nonneg (le_max_left _ _) h.le
  · norm_num

theorem deficit_rectangle (a b aL aU bL bU : ℝ)
    (haL : 0 ≤ aL) (hbL : 0 ≤ bL)
    (ha : aL ≤ a) (hA : a ≤ aU) (hb : bL ≤ b) (hB : b ≤ bU) :
    |a-b| ≤ max (deficitFrac aU bL) (deficitFrac bU aL) * (a+b) := by
  have ha0 := haL.trans ha
  have hb0 := hbL.trans hb
  have H0 := add_nonneg ha0 hb0
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) H0)
    unfold deficitFrac
    split_ifs with hh
    · exact deficit_one_side a b aU bL ha0 hb0 hA hb hbL h hh
    · linarith only [hb0]
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) H0)
    unfold deficitFrac
    split_ifs with hh
    · simpa only [add_comm b a] using deficit_one_side b a bU aL hb0 ha0 hB ha haL h hh
    · linarith only [ha0]

theorem deficit_tent_bound (a b aL aU bL bU J E : ℝ)
    (haL : 0 ≤ aL) (hbL : 0 ≤ bL)
    (ha : aL ≤ a) (hA : a ≤ aU) (hb : bL ≤ b) (hB : b ≤ bU)
    (hE : 0 ≤ E) (hZero : J ≤ |a-b|) (hJ : ((a+b)/2)*J ≤ |a-b| * E) :
    J ≤ 2*max (deficitFrac aU bL) (deficitFrac bU aL) * E := by
  let r := max (deficitFrac aU bL) (deficitFrac bU aL)
  have Hr : 0 ≤ r := (deficitFrac_nonneg aU bL).trans (le_max_left _ _)
  have H0 := add_nonneg (haL.trans ha) (hbL.trans hb)
  rcases eq_or_lt_of_le H0 with h | h
  · have h0 : a = 0 := by linarith only [h,haL.trans ha,hbL.trans hb]
    have h1 : b = 0 := by linarith only [h,h0]
    simp only [h0,h1,sub_self,abs_zero] at hZero
    exact hZero.trans (by positivity)
  have bound := mul_le_mul_of_nonneg_right (deficit_rectangle a b aL aU bL bU haL hbL ha hA hb hB) hE
  apply le_of_mul_le_mul_left _ (by linarith only [h] : 0 < (a+b)/2)
  change (a+b)/2*J ≤ (a+b)/2*(2*r*E)
  change |a-b| * E ≤ (r*(a+b))*E at bound
  nlinarith only [hJ,bound]

def deficitDyadic (A B : ℤ) : ℤ :=
  cappedRatioHigh (max 0 (A-B)) (A+B)

theorem deficitDyadic_sound (A B : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    deficitFrac (scaled A : ℝ) (scaled B : ℝ)
      ≤ (scaled (deficitDyadic A B) : ℝ) := by
  have HA : (0:ℝ) ≤ (scaled A : ℝ) := by
    exact_mod_cast (show (0:ℚ) ≤ scaled A by simpa only [scaled_zero] using scaled_mono hA)
  have HB : (0:ℝ) ≤ (scaled B : ℝ) := by
    exact_mod_cast (show (0:ℚ) ≤ scaled B by simpa only [scaled_zero] using scaled_mono hB)
  let a := (scaled A : ℝ)
  let b := (scaled B : ℝ)
  have hd : (scaled (A+B) : ℝ) = a+b := by simp only [a,b,scaled_add,Rat.cast_add]
  have hn : (scaled (max 0 (A-B)) : ℝ) = max 0 (a-b) := by
    simp only [a,b,sub_eq_add_neg,scaled_add,scaled_neg,scaled_max,scaled_zero,
      Rat.cast_add,Rat.cast_neg,Rat.cast_max,Rat.cast_zero]
  have h1 : deficitFrac a b ≤ 1 := by
    unfold deficitFrac
    split_ifs with h
    · exact (div_le_one h).mpr (max_le h.le (by dsimp [a,b]; linarith only [HB]))
    · exact le_rfl
  have H : (a+b)*deficitFrac a b ≤ max 0 (a-b) := by
    unfold deficitFrac
    split_ifs with h
    · rw [mul_div_cancel₀ (max 0 (a-b)) h.ne']
    · rw [mul_one]
      exact (le_of_not_gt h).trans (le_max_left _ _)
  change deficitFrac a b ≤ (scaled (deficitDyadic A B) : ℝ)
  exact ratio_sound hn.ge hd.le (deficitFrac_nonneg a b) h1 H

theorem stop_factored_lower {lvl d E s H lvlL dL EL sU : ℝ}
    (hd : 0 ≤ dL) (hdL : dL ≤ d) (hLvl : lvlL ≤ lvl) (hE : EL ≤ E)
    (hs : s ≤ sU) (hs1 : s ≤ 1)
    (h : lvl+d+max 0 (E-d*s) ≤ H) :
    lvlL+EL+dL*max 0 (1-sU) ≤ H := by
  have hs0 : 0 ≤ max 0 (1-sU) := le_max_left _ _
  have hsL : max 0 (1-sU) ≤ 1-s := max_le (sub_nonneg.mpr hs1) (sub_le_sub_left hs 1)
  have hp := mul_le_mul hdL hsL hs0 (hd.trans hdL)
  have hm := le_max_right (0:ℝ) (E-d*s)
  nlinarith only [h,hLvl,hE,hp,hm]

def tighterJ (bμ bcap bmean bw bz : IB) : ℤ :=
  let D₁ := maxZero (add bmean (neg bw))
  let D₂ := maxZero (add bmean (neg bz))
  let E := maxZero (add bμ (neg bcap))
  let r := max (deficitDyadic D₁.hi D₂.lo) (deficitDyadic D₂.hi D₁.lo)
  up (2*r*E.hi) S

theorem tighterJ_sound {bμ bcap bmean bw bz : IB}
    {μ cap lvl l w z space gap rat k q r J H : ℝ}
    (tμ : DH bμ μ) (tc : DH bcap cap) (tl : DH bmean l)
    (tw : DH bw w) (tz : DH bz z)
    (hw : w ≤ l) (hz : z ≤ l)
    (row : OrderValueBox.RowHyp μ cap lvl l w z space gap rat k q r J H) :
    J ≤ (scaled (tighterJ bμ bcap bmean bw bz) : ℝ) := by
  let D₁ := maxZero (add bmean (neg bw))
  let D₂ := maxZero (add bmean (neg bz))
  let B := maxZero (add bμ (neg bcap))
  let E := max 0 (μ-cap)
  have tD₁ : DH D₁ (l-w) := by
    have A := maxZero_sound (add_sound tl (neg_sound tw))
    change DH D₁ (max 0 (l+-w)) at A
    rw [← sub_eq_add_neg, max_eq_right (sub_nonneg.mpr hw)] at A
    exact A
  have tD₂ : DH D₂ (l-z) := by
    have A := maxZero_sound (add_sound tl (neg_sound tz))
    change DH D₂ (max 0 (l+-z)) at A
    rw [← sub_eq_add_neg, max_eq_right (sub_nonneg.mpr hz)] at A
    exact A
  have tE : DH B E := by
    simpa only [B,E,sub_eq_add_neg] using maxZero_sound (add_sound tμ (neg_sound tc))
  have i₁ : 0 ≤ D₁.lo := le_max_left _ _
  have i₂ : 0 ≤ D₂.lo := le_max_left _ _
  have i₁h : 0 ≤ D₁.hi := le_max_left _ _
  have i₂h : 0 ≤ D₂.hi := le_max_left _ _
  have lo₁ : (0:ℝ) ≤ (scaled D₁.lo : ℝ) := by
    exact_mod_cast (show (0:ℚ) ≤ scaled D₁.lo by simpa only [scaled_zero] using scaled_mono i₁)
  have lo₂ : (0:ℝ) ≤ (scaled D₂.lo : ℝ) := by
    exact_mod_cast (show (0:ℚ) ≤ scaled D₂.lo by simpa only [scaled_zero] using scaled_mono i₂)
  have hmid : max 0 (l-(w+z)*(1/2)) = ((l-w)+(l-z))/2 := by
    rw [max_eq_right (by linarith only [hw,hz])]
    ring
  have hgap : |(l-w)-(l-z)| = |w-z| := by
    rw [show l-w-(l-z) = z-w by ring, abs_sub_comm]
  have r1 : r ≤ 1 := row.rs.trans (mul_le_one₀ row.k1 row.q0 row.q1)
  have hJ0 : J ≤ |(l-w)-(l-z)| := by
    rw [hgap,row.tent]
    exact mul_le_of_le_one_right (abs_nonneg _) r1
  have hJ : ((l-w+(l-z))/2)*J ≤ |(l-w)-(l-z)| * E := by
    rw [hgap,row.tent,←hmid]
    calc
      _ = |w-z| * (max 0 (l-(w+z)*(1/2))*r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left row.limit (abs_nonneg _)
  have E0 : 0 ≤ E := le_max_left _ _
  have T := deficit_tent_bound (l-w) (l-z) _ _ _ _ J E lo₁ lo₂ tD₁.1 tD₁.2 tD₂.1 tD₂.2 E0 hJ0 hJ
  let c := max (deficitDyadic D₁.hi D₂.lo) (deficitDyadic D₂.hi D₁.lo)
  let a := max (deficitFrac (scaled D₁.hi : ℝ) (scaled D₂.lo : ℝ))
      (deficitFrac (scaled D₂.hi : ℝ) (scaled D₁.lo : ℝ))
  have ha : 0 ≤ a := (deficitFrac_nonneg _ _).trans (le_max_left _ _)
  have C : a ≤ (scaled c : ℝ) := by
    simp only [a,c,scaled_max,Rat.cast_max]
    exact max_le_max (deficitDyadic_sound _ _ i₁h i₂) (deficitDyadic_sound _ _ i₂h i₁)
  have Eq : (scaled (2*c) : ℝ) = 2*(scaled c : ℝ) := by
    rw [show 2*c=c+c by ring,scaled_add,Rat.cast_add,two_mul]
  change J ≤ (scaled (up (2*c*B.hi) S) : ℝ)
  calc
    J ≤ 2*a*E := T
    _ ≤ 2*(scaled c : ℝ)*(scaled B.hi : ℝ) :=
      mul_le_mul (by linarith only [C]) tE.2 E0 (by linarith only [ha,C])
    _ ≤ _ := by rw [←Eq]; exact_mod_cast upper_scaled (2*c) B.hi

#print axioms tighterJ_sound
#print axioms stop_factored_lower
#print axioms deficitDyadic_sound
#print axioms deficit_rectangle
#print axioms deficit_tent_bound
end
end OrderValueDyadic
