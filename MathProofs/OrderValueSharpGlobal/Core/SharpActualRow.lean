import MathProofs.OrderValueSharpGlobal.Core.StrongRowBridge
namespace OrderValue

noncomputable def actualStrongBound (a b x y z p u v k : ℝ) : ℝ :=
  let E := b-u
  let V := b-v
  let s := (p-x)/(1-b)
  let S₂ := (u-y)/(1-a)
  let S₃ := (v-z)/(b-a)
  let t₂ := a-(p+z)/2
  let t₃ := a-(x+y)/2
  let d₂ := z-p
  let d₃ := y-x
  let B := b-y
  let q := 1-a
  let α := k*(1-s)/2
  let opt := fun e : ℝ => max 0 (max (-(e*B)) (d₂*B/(q+t₂)-e*(B*t₂/(q+t₂))))
  let J := min (min (d₂*S₂) (d₂*(E/t₂))+s*|E-V|-α*(E+V))
    (max (opt (α-s)-(α+s)*V) (opt (α+s)-(α-s)*V))
  let U₃ := min (d₃*S₃) (d₃*((1-v)/t₃))
  let L₂ := 1+t₂+max 0 (E-S₂*t₂)
  let L₃ := max 1 (b+t₃+max 0 (1-b+V-S₃*t₃))
  J+U₃-k*(1+a-p+L₂+L₃)

theorem actual_stronger_margin {n m l : ℕ} (X : Law n) (Y : Law m) (Z : Law l)
    {a b k : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (hk : 0 ≤ k)
    (hX : mu X = a) (hY : mu Y = b) (hZ : mu Z = 1)
    (hpz : cap X 1 ≤ cap Z a) (hxy : cap X b ≤ cap Y a)
    (ht₂ : 0 < a-(cap X 1+cap Z a)/2) (ht₃ : 0 < a-(cap X b+cap Y a)/2) :
    12*(R3 X Y Z-H3 X Y Z)-k*(3*H3 X Y Z) ≤
      actualStrongBound a b (cap X b) (cap Y a) (cap Z a) (cap X 1) (cap Y 1) (cap Z b) k := by
  let x := cap X b
  let y := cap Y a
  let z := cap Z a
  let p := cap X 1
  let u := cap Y 1
  let v := cap Z b
  have hb0 : 0 ≤ b := ha.trans hab.le
  have ha1 : a < 1 := hab.trans hb
  have ub : u ≤ b := hY ▸ (cap_bounds Y 1 zero_le_one).2.1
  have vb : v ≤ b := (cap_bounds Z b hb0).2.2
  have pa : p ≤ a := hX ▸ (cap_bounds X 1 zero_le_one).2.1
  have za : z ≤ a := (cap_bounds Z a ha).2.2
  have xa : x ≤ a := hX ▸ (cap_bounds X b hb0).2.1
  have ya : y ≤ a := (cap_bounds Y a ha).2.2
  have h_E : 0 ≤ b-u := sub_nonneg.mpr ub
  have h_EB : b-u ≤ b-y := sub_le_sub_left (cap_steps Y a 1 ha1.le).1 _
  have h_B : 0 ≤ b-y := h_E.trans h_EB
  have abs₁ : |u-v|=|(b-u)-(b-v)| := by
    rw [show b-u-(b-v) = -(u-v) by ring, abs_neg]
  have G₁ := sharp_row_stats X hb zero_le_one ub vb
  have G₂ := sharp_row_stats Y ha1 zero_le_one pa za
  have G₃ := sharp_row_stats Z hab hb0 xa ya
  have H₁ := sharp_first_actual_row X Y Z hb0 hb hY
  have H₂ := sharp_second_actual_row X Y Z ha ha1 hX hpz ht₂
  have H₃ := sharp_third_actual_row X Y Z ha hab hX hZ hxy ht₃
  dsimp only at G₁ G₂ G₃ H₁ H₂ H₃
  have j₁ : sharpRowTent X 1 b u v ≤ ((p-x)/(1-b))*|(b-u)-(b-v)| := by
    simpa only [abs₁,mul_comm] using (sharp_row_stats X hb zero_le_one ub vb).2.1
  have h₁ : 1+a-p+(1-(p-x)/(1-b))*((b-u)+(b-v))/2 ≤ sharpRowStop X 1 b u v := by
    simpa only [hX] using H₁.2
  have h₂ : 1+(b-u)+(1-(u-y)/(1-a))*(a-(p+z)/2) ≤ sharpRowStop Y 1 a p z := by
    simpa only [hY] using G₂.2.2.2.2.1
  have h₃ : 1+(b-v)+(1-(v-z)/(b-a))*(a-(x+y)/2) ≤ sharpRowStop Z b a x y := by
    have H := G₃.2.2.2.2.1
    rw [hZ] at H
    convert H using 1 <;> ring
  have h₂a : sharpRowTent Y 1 a p z ≤ (z-p)*(((b-y)-(b-u))/(1-a)) := by
    convert H₂.1 using 2 <;> ring
  have h₂b : sharpRowTent Y 1 a p z ≤ (z-p)*((b-u)/(a-(p+z)/2)) := by
    simpa only [hY] using H₂.2.1
  have mid := rowwise_general_bridge hk G₁.1 ht₂ (sub_pos.mpr ha1) h_B h_E h_EB
    j₁ h₂a h₂b H₃.1.1 H₃.2.1 h₁ H₂.2.2 h₂ H₃.2.2 h₃ H₃.1.2
  have rows := sharp_rows_identification X Y Z hX hY hZ
  dsimp only at rows
  rw [rows.1,rows.2]
  dsimp only at mid
  rw [show b-y-(b-u)=u-y by ring] at mid
  exact mid

#print axioms actual_stronger_margin
end OrderValue
