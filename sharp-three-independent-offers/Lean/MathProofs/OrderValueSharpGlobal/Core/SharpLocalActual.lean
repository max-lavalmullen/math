import MathProofs.OrderValueSharpGlobal.Joins.LocalIntervalJoinAlt
namespace OrderValue
noncomputable section
def sharpRowTent {n : ℕ} (X : Law n) (u m w z : ℝ) : ℝ :=
  tentMean X (u+m-max w z) (u+m-min w z)

def sharpRowStop {n : ℕ} (X : Law n) (u m w z : ℝ) : ℝ :=
  stop X (u+(m-(w+z)/2))

theorem sharp_row_stats {n : ℕ} (X : Law n) {t u m w z : ℝ}
    (htu : t < u) (hu : 0 ≤ u) (hw : w ≤ m) (hz : z ≤ m) :
    let d := |w-z|
    let δ := m-(w+z)/2
    let E := mu X-cap X u
    let s := (cap X u-cap X t)/(u-t)
    let J := sharpRowTent X u m w z
    let H := sharpRowStop X u m w z
    0 ≤ s ∧ J ≤ d*s ∧ δ*J ≤ d*E ∧ u+δ ≤ H ∧
      u+E+(1-s)*δ ≤ H ∧ mu X ≤ H := by
  dsimp only
  let l := u+m-max w z
  let h := u+m-min w z
  have hul : u ≤ l := by dsimp [l]; linarith only [max_le hw hz]
  have hlh : l ≤ h := by
    dsimp [l,h]
    linarith only [(min_le_left w z).trans (le_max_left w z)]
  have hd : h-l = |w-z| := by
    dsimp [l,h]
    rcases le_total w z with h₁|h₁
    · rw [max_eq_right h₁,min_eq_left h₁,abs_of_nonpos (sub_nonpos.mpr h₁)]; ring
    · rw [max_eq_left h₁,min_eq_right h₁,abs_of_nonneg (sub_nonneg.mpr h₁)]; ring
  have hm : (l+h)/2 = u+(m-(w+z)/2) := by
    dsimp [l,h]
    linarith only [min_add_max w z]
  have H := uniform_cutoff_envelope X t u l h htu.le hu hul hlh
  dsimp only at H
  rw [hd,hm, cutoffSlope, if_pos htu] at H
  have hs := div_nonneg (sub_nonneg.mpr (cap_steps X t u htu.le).1) (sub_nonneg.mpr htu.le)
  refine ⟨hs,H.1,?_,?_,?_,stop_ge_mu X _⟩
  · have A := H.2.1
    change (u + (m - (w+z)/2) - u) * sharpRowTent X u m w z ≤ _ at A
    rwa [add_sub_cancel_left] at A
  · exact le_trans (le_add_of_nonneg_right (le_max_left 0 _)) H.2.2
  · have T := le_max_right 0 (mu X-cap X u-(u+(m-(w+z)/2)-u)*((cap X u-cap X t)/(u-t)))
    have A := add_le_add_left T (u+(m-(w+z)/2))
    have B := A.trans H.2.2
    change _ ≤ sharpRowStop X u m w z at B
    rw [add_sub_cancel_left] at B
    convert B using 1 <;> ring

theorem sharp_cap_coordinates {n m : ℕ} (X : Law n) (Z : Law m)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    0 ≤ cap X b-b*cap X 1 ∧
      0 ≤ b-cap Z b-(b/a)*(a-cap Z a) := by
  have hb0 : 0 ≤ b := ha.le.trans hab
  have t := cap_divided_difference X 0 b 1 hb0 hb
  have u := cap_divided_difference Z 0 a b ha.le hab
  rw [cap_at_zero] at t u
  simp only [sub_zero] at t u
  constructor
  · nlinarith only [t]
  · have v : cap Z b ≤ (b/a)*cap Z a := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ ha).2
      nlinarith only [u]
    have h : (b/a)*a = b := div_mul_cancel₀ b ha.ne'
    nlinarith only [v,h]

#print axioms sharp_cap_coordinates
#print axioms sharp_row_stats
theorem sharp_first_actual_row {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1) (hy : mu Y = b) :
    let v := cap Z b
    let u := cap Y 1
    let E := b-u
    let V := b-v
    let s := (cap X 1-cap X b)/(1-b)
    sharpRowTent X 1 b u v ≤ s*(E+V) ∧
      1+mu X-cap X 1+(1-s)*(E+V)/2 ≤ sharpRowStop X 1 b u v := by
  let v := cap Z b
  let u := cap Y 1
  have hv : v ≤ b := (cap_bounds Z b hb0).2.2
  have hu : u ≤ b := by rw [← hy]; exact (cap_bounds Y 1 zero_le_one).2.1
  have Q := sharp_row_stats X hb zero_le_one hu hv
  dsimp only at Q ⊢
  have hwidth : |u-v| ≤ (b-u)+(b-v) := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨Q.2.1.trans ?_, ?_⟩
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_right hwidth Q.1
  · rcases Q.2.2.2.2 with ⟨q,_⟩
    convert q using 1 <;> ring

#print axioms sharp_first_actual_row

theorem sharp_second_actual_row {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (hx : mu X = a)
    (horder : cap X 1 ≤ cap Z a)
    (hδ : 0 < a-(cap X 1+cap Z a)/2) :
    let p := cap X 1
    let z := cap Z a
    let t := a-(p+z)/2
    let J := sharpRowTent Y 1 a p z
    J ≤ (z-p)*((cap Y 1-cap Y a)/(1-a)) ∧
      J ≤ (z-p)*((mu Y-cap Y 1)/t) ∧
      1+t ≤ sharpRowStop Y 1 a p z := by
  have h1 : cap X 1 ≤ a := hx ▸ (cap_bounds X 1 zero_le_one).2.1
  have h2 : cap Z a ≤ a := (cap_bounds Z a ha0).2.2
  have Q := sharp_row_stats Y ha zero_le_one h1 h2
  dsimp only at Q ⊢
  rw [abs_of_nonpos (sub_nonpos.mpr horder), neg_sub] at Q
  refine ⟨Q.2.1, ?_, Q.2.2.2.1⟩
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hδ).mpr (by rw [mul_comm]; exact Q.2.2.1)

theorem sharp_third_actual_row {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hx : mu X = a) (hz : mu Z = 1)
    (horder : cap X b ≤ cap Y a)
    (hδ : 0 < a-(cap X b+cap Y a)/2) :
    let x := cap X b
    let y := cap Y a
    let t := a-(x+y)/2
    let J := sharpRowTent Z b a x y
    let H := sharpRowStop Z b a x y
    (J ≤ (y-x)*((cap Z b-cap Z a)/(b-a)) ∧ 1 ≤ H) ∧
      (J ≤ (y-x)*((1-cap Z b)/t) ∧ b+t ≤ H) := by
  have hb0 := ha0.trans hab.le
  have h1 : cap X b ≤ a := hx ▸ (cap_bounds X b hb0).2.1
  have h2 : cap Y a ≤ a := (cap_bounds Y a ha0).2.2
  have Q := sharp_row_stats Z hab hb0 h1 h2
  dsimp only at Q ⊢
  rw [abs_of_nonpos (sub_nonpos.mpr horder), neg_sub, hz] at Q
  refine ⟨⟨Q.2.1,Q.2.2.2.2.2⟩,?_,Q.2.2.2.1⟩
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hδ).mpr (by rw [mul_comm]; exact Q.2.2.1)

#print axioms sharp_second_actual_row
#print axioms sharp_third_actual_row

theorem sharp_rows_identification {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    {a b : ℝ} (hx : mu X = a) (hy : mu Y = b) (hz : mu Z = 1) :
    let x := cap X b
    let y := cap Y a
    let z := cap Z a
    let p := cap X 1
    let u := cap Y 1
    let v := cap Z b
    12*(R3 X Y Z-H3 X Y Z) =
      sharpRowTent X 1 b u v + sharpRowTent Y 1 a p z + sharpRowTent Z b a x y ∧
    3*H3 X Y Z =
      sharpRowStop X 1 b u v + sharpRowStop Y 1 a p z + sharpRowStop Z b a x y := by
  dsimp only
  have P₁ : min (after Y Z) (after Z Y) = 1+b-max (cap Y 1) (cap Z b) ∧
      max (after Y Z) (after Z Y) = 1+b-min (cap Y 1) (cap Z b) := by
    simpa only [hy,hz,add_comm b 1] using paired_thresholds Y Z
  have P₂ : min (after X Z) (after Z X) = 1+a-max (cap X 1) (cap Z a) ∧
      max (after X Z) (after Z X) = 1+a-min (cap X 1) (cap Z a) := by
    simpa only [hx,hz,add_comm a 1] using paired_thresholds X Z
  have P₃ : min (after X Y) (after Y X) = b+a-max (cap X b) (cap Y a) ∧
      max (after X Y) (after Y X) = b+a-min (cap X b) (cap Y a) := by
    simpa only [hx,hy,add_comm a b] using paired_thresholds X Y
  have Mid {i j : ℕ} (L : Law i) (M : Law j) (v w : ℝ)
      (hmin : min (after L M) (after M L) = v) (hmax : max (after L M) (after M L) = w) :
      averageAfter L M=(v+w)/2 := by
    unfold averageAfter
    rw [←hmin,←hmax,min_add_max]
  constructor
  · have J := r3_gap_tents X Y Z
    rw [P₁.1,P₁.2,P₂.1,P₂.2,P₃.1,P₃.2] at J
    exact J
  · have H := h3_stops X Y Z
    rw [Mid Y Z _ _ P₁.1 P₁.2, Mid X Z _ _ P₂.1 P₂.2,
      Mid X Y _ _ P₃.1 P₃.2] at H
    unfold sharpRowStop
    rw [show (1+b-max (cap Y 1) (cap Z b)+(1+b-min (cap Y 1) (cap Z b)))/2
      = 1+(b-(cap Y 1+cap Z b)/2) by linarith only [min_add_max (cap Y 1) (cap Z b)]] at H
    rw [show (1+a-max (cap X 1) (cap Z a)+(1+a-min (cap X 1) (cap Z a)))/2
      = 1+(a-(cap X 1+cap Z a)/2) by linarith only [min_add_max (cap X 1) (cap Z a)]] at H
    rw [show (b+a-max (cap X b) (cap Y a)+(b+a-min (cap X b) (cap Y a)))/2
      = b+(a-(cap X b+cap Y a)/2) by linarith only [min_add_max (cap X b) (cap Y a)]] at H
    exact H
#print axioms sharp_rows_identification

/-- Coarse rational bounds suffice for all guards in the smallest local box. -/
theorem sharp_local_guards {a b p w y z k : ℝ}
    (ha0 : 54/100 ≤ a) (ha1 : a ≤ 55/100)
    (hb0 : 72/100 ≤ b) (hb1 : b ≤ 74/100)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 3/1000)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 3/1000)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 3/1000)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 3/1000)
    (hk0 : 17/100 ≤ k) (hk1 : k ≤ 18/100) :
    let x := b*p+w
    let s := (p-x)/(1-b)
    let e := k*(1-s)/2-s
    let t₂ := (a-p+z)/2
    let d₂ := a-p-z
    let t₃ := (a+y-x)/2
    let A := (a-k/2*(a/2))/(1-a+a/2)
    let τ := 1-A/(2+k)
    p ≤ a-z ∧ x ≤ a-y ∧ 0 < t₂ ∧ 0 < t₃ ∧
      0 ≤ e ∧ e*t₂ ≤ d₂ ∧ 0 ≤ τ ∧ τ ≤ 1 := by
  let x := b*p+w
  let s := (p-x)/(1-b)
  let e := k*(1-s)/2-s
  let t₂ := (a-p+z)/2
  let d₂ := a-p-z
  let t₃ := (a+y-x)/2
  let A := (a-k/2*(a/2))/(1-a+a/2)
  let τ := 1-A/(2+k)
  change p ≤ a-z ∧ x ≤ a-y ∧ 0 < t₂ ∧ 0 < t₃ ∧
    0 ≤ e ∧ e*t₂ ≤ d₂ ∧ 0 ≤ τ ∧ τ ≤ 1
  have x0 : 0 ≤ x := add_nonneg (mul_nonneg (by linarith) hp0) hw0
  have x1 : x ≤ 6/1000 := by
    dsimp [x]
    have H := mul_le_mul_of_nonneg_right (show b ≤ 1 by linarith) hp0
    linarith only [H,hp1,hw1]
  have den : 0 < 1-b := by linarith
  have s0 : -(3/100 : ℝ) ≤ s := by
    apply (le_div_iff₀ den).2
    linarith only [x1,hp0,hb1]
  have s1 : s ≤ 2/100 := by
    apply (div_le_iff₀ den).2
    linarith only [x0,hp1,hb1]
  have e0 : 0 ≤ e := by
    dsimp [e]
    have H := mul_le_mul (show (17/100 : ℝ) ≤ k by exact hk0)
      (show (98/100 : ℝ) ≤ 1-s by linarith) (by norm_num) (by linarith)
    linarith only [H,s1]
  have e1 : e ≤ 13/100 := by
    dsimp [e]
    have H := mul_le_mul hk1 (show 1-s ≤ (103/100 : ℝ) by linarith)
      (by linarith) (by norm_num)
    linarith only [H,s0]
  have t0 : 0 < t₂ := by dsimp [t₂]; linarith
  have t1 : t₂ ≤ 28/100 := by dsimp [t₂]; linarith
  have hh : e*t₂ ≤ d₂ := by
    have H := mul_le_mul e1 t1 t0.le (by norm_num)
    dsimp [d₂]; linarith only [H,ha0,hp1,hz1]
  have dA : 0 < 1-a+a/2 := by linarith
  have A0 : 0 ≤ A := by
    apply div_nonneg _ dA.le
    have H := mul_le_mul_of_nonneg_right (show k/2 ≤ 1 by linarith) (show 0 ≤ a/2 by linarith)
    linarith only [H,ha0]
  have A1 : A ≤ 1 := by
    apply (div_le_one dA).2
    have H := mul_nonneg (show 0 ≤ k/2 by linarith) (show 0 ≤ a/2 by linarith)
    linarith only [H,ha1]
  have dt : 0 < 2+k := by linarith
  have l : 0 ≤ τ := sub_nonneg.mpr ((div_le_one dt).2 (by linarith))
  have u : τ ≤ 1 := sub_le_self _ (div_nonneg A0 dt.le)
  exact ⟨by linarith, by linarith, t0, by dsimp [t₃]; linarith, e0, hh, l, u⟩

#print axioms sharp_local_guards

/-- Combine the rowwise gain bounds with the matching lower payoff bounds.
The two cases share the same optimized penalty for the second-row deficit. -/
theorem rowwise_deficit_bridge
    {a b p s E V t2 t3 d2 d3 B q U W k J1 J2 J3 H1 H2 H3 : ℝ}
    (hk : 0 ≤ k) (ht : 0 < t2) (hq : 0 < q)
    (he : 0 ≤ k*(1-s)/2-s) (hd : (k*(1-s)/2-s)*t2 ≤ d2)
    (hj1 : J1 ≤ s*(E+V))
    (hj2a : J2 ≤ d2*((B-E)/q)) (hj2b : J2 ≤ d2*(E/t2))
    (hh1 : 1+a-p+(1-s)*(E+V)/2 ≤ H1)
    (hh2 : 1+t2 ≤ H2)
    (branch1 : J3 ≤ d3*U ∧ 1 ≤ H3) (branch2 : J3 ≤ d3*W ∧ b+t3 ≤ H3) :
    let e := k*(1-s)/2-s
    let C := (d2-e*t2)*B/(q+t2) - k*(2+a-p+t2)-e*V
    (J1+J2+J3) - k*(H1+H2+H3) ≤
      min (C + d3*U - k) (C + d3*W - k*(b+t3)) := by
  dsimp
  have H := two_line_deficit_balance ht hq he hd hj2a hj2b
  have H1' := mul_le_mul_of_nonneg_left hh1 hk
  have H2' := mul_le_mul_of_nonneg_left hh2 hk
  apply le_min
  · have H3' := mul_le_mul_of_nonneg_left branch1.2 hk
    linarith only [H, H1', H2', H3', hj1, branch1.1]
  · have H3' := mul_le_mul_of_nonneg_left branch2.2 hk
    linarith only [H, H1', H2', H3', hj1, branch2.1]

#print axioms rowwise_deficit_bridge


theorem sharp_local_from_envelope {n m l : ℕ} (X : Law n) (Y : Law m) (Z : Law l)
    {a b k : ℝ} (hX : mu X = a) (hY : mu Y = b) (hZ : mu Z = 1)
    (ha0 : 54/100 ≤ a) (ha1 : a ≤ 55/100)
    (hb0 : 72/100 ≤ b) (hb1 : b ≤ 74/100)
    (hk0 : 17/100 ≤ k) (hk1 : k ≤ 18/100)
    (hp1 : cap X 1 ≤ 3/1000)
    (hw1 : cap X b-b*cap X 1 ≤ 3/1000)
    (hy1 : a-cap Y a ≤ 3/1000) (hz1 : a-cap Z a ≤ 3/1000)
    (hCert : replayExpr a b k (cap X 1) (cap X b-b*cap X 1)
      (a-cap Y a) (a-cap Z a) (b-cap Z b-(b/a)*(a-cap Z a)) ≤ 0) :
    (4/(4+k))*R3 X Y Z ≤ H3 X Y Z := by
  let x := cap X b
  let y := cap Y a
  let z := cap Z a
  let p := cap X 1
  let u := cap Y 1
  let v := cap Z b
  let W := x-b*p
  let Yd := a-y
  let Zd := a-z
  let D := b-v-(b/a)*Zd
  let E := b-u
  let V := b-v
  let s := (p-x)/(1-b)
  let e := k*(1-s)/2-s
  let t₂ := (a-p+Zd)/2
  let d₂ := a-p-Zd
  let t₃ := (a+Yd-x)/2
  let d₃ := a-Yd-x
  let B := b-a+Yd
  let q := 1-a
  let U := (b-a+Zd-V)/(b-a)
  let T := (1-b+V)/t₃
  let A := (a-k/2*(a/2))/(1-a+a/2)
  let τ := 1-A/(2+k)
  let C := (d₂-e*t₂)*B/(q+t₂)-k*(2+a-p+t₂)-e*V
  let F₁ := C+d₃*U-k
  let F₂ := C+d₃*T-k*(b+t₃)
  have ha : 0 < a := by linarith
  have hab : a < b := by linarith
  have hb : b < 1 := by linarith
  have hk : 0 ≤ k := by linarith
  have q0 : 0 < q := by dsimp [q]; linarith
  have hp0 : 0 ≤ p := (cap_bounds X 1 zero_le_one).1
  have hw0 : 0 ≤ W := (sharp_cap_coordinates X Z ha hab.le hb.le).1
  have hy0 : 0 ≤ Yd := sub_nonneg.mpr (cap_bounds Y a ha.le).2.2
  have hz0 : 0 ≤ Zd := sub_nonneg.mpr (cap_bounds Z a ha.le).2.2
  have xW : b*p+W=x := by dsimp [W]; ring
  have VD : b*Zd/a+D=V := by dsimp [D,V]; ring
  have G := sharp_local_guards ha0 ha1 hb0 hb1 hp0 hp1 hw0 hw1 hy0 hy1 hz0 hz1 hk0 hk1
  dsimp only at G
  rw [xW] at G
  obtain ⟨gp,gx,gt₂,gt₃,ge,gd,gw0,gw1⟩ := G
  have pz : p ≤ z := by dsimp [Zd] at gp; linarith
  have xy : x ≤ y := by dsimp [Yd] at gx; linarith
  have eqt₂ : a-(p+z)/2=t₂ := by dsimp [t₂,Zd]; ring
  have eqt₃ : a-(x+y)/2=t₃ := by dsimp [t₃,Yd]; ring
  have R₁ := sharp_first_actual_row X Y Z (by linarith : 0 ≤ b) hb hY
  have R₂ := sharp_second_actual_row X Y Z ha.le (by linarith : a < 1) hX pz (eqt₂.symm ▸ gt₂)
  have R₃ := sharp_third_actual_row X Y Z ha.le hab hX hZ xy (eqt₃.symm ▸ gt₃)
  dsimp only at R₁ R₂ R₃
  change sharpRowTent X 1 b u v ≤ s*(E+V) ∧ _ ≤ sharpRowStop X 1 b u v at R₁
  change sharpRowTent Y 1 a p z ≤ (z-p)*((u-y)/q) ∧
    sharpRowTent Y 1 a p z ≤ (z-p)*((mu Y-u)/(a-(p+z)/2)) ∧ _ at R₂
  change (sharpRowTent Z b a x y ≤ (y-x)*((v-z)/(b-a)) ∧ _) ∧
    sharpRowTent Z b a x y ≤ (y-x)*((1-v)/(a-(x+y)/2)) ∧ _ at R₃
  rw [hY, eqt₂] at R₂
  rw [eqt₃] at R₃
  have ed₂ : z-p=d₂ := by dsimp [d₂,Zd]; ring
  have ed₃ : y-x=d₃ := by dsimp [d₃,Yd]; ring
  have eB : u-y=B-E := by dsimp [B,E,Yd]; ring
  have eU : (v-z)/(b-a)=U := by dsimp [U,V,Zd]; congr 1 <;> ring
  have eT : (1-v)/t₃=T := by dsimp [T,V]; congr 1 <;> ring
  rw [ed₂,eB] at R₂
  rw [ed₃,eU,eT] at R₃
  have ZH₁ : 1+a-p+(1-s)*(E+V)/2 ≤ sharpRowStop X 1 b u v := by
    have H := R₁.2
    change 1+mu X-p+(1-s)*(E+V)/2 ≤ _ at H
    rwa [hX] at H
  have hh := rowwise_deficit_bridge hk gt₂ q0 ge gd R₁.1 R₂.1 R₂.2.1 ZH₁ R₂.2.2 R₃.1 R₃.2
  have K := sharp_rows_identification X Y Z hX hY hZ
  dsimp only at K
  have bb : 12*(R3 X Y Z-H3 X Y Z)-k*(3*H3 X Y Z) ≤ min F₁ F₂ := by
    rw [K.1,K.2]
    exact hh
  have g := blend_upper gw0 gw1 (bb.trans (min_le_left F₁ F₂)) (bb.trans (min_le_right F₁ F₂))
  have eq : replayExpr a b k p W Yd Zd D = τ*F₁+(1-τ)*F₂ := by
    rw [replayExpr_parts]
    rw [xW,VD]
    simp only [F₁,F₂,C,d₂,d₃,U,T]
    ring
  exact retention_from_difference hk (g.trans (eq ▸ hCert))

#print axioms sharp_local_from_envelope


theorem sharp_local_normalized_laws {n m l : ℕ} (X : Law n) (Y : Law m) (Z : Law l)
    {a b : ℝ} (hX : mu X = a) (hY : mu Y = b) (hZ : mu Z = 1)
    (pa : InBounds (540498589/1000000000) (545498589/1000000000) a)
    (pb : InBounds (145200141/200000000) (146200141/200000000) b)
    (pp : cap X 1 ≤ 1/400)
    (pw : cap X b-b*cap X 1 ≤ 1/400)
    (py : a-cap Y a ≤ 1/400) (pz : a-cap Z a ≤ 1/400)
    (pd : b-cap Z b-(b/a)*(a-cap Z a) ≤ 1/400) :
    let k := (200-16*Real.sqrt 102)/217
    (4/(4+k))*R3 X Y Z ≤ H3 X Y Z := by
  dsimp only
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) pa.1
  have hab : a < b := lt_of_le_of_lt pa.2 (lt_of_lt_of_le (by norm_num) pb.1)
  have hb : b ≤ 1 := pb.2.trans (by norm_num)
  obtain ⟨hw,hd⟩ := sharp_cap_coordinates X Z ha hab.le hb
  have p0 := (cap_bounds X 1 zero_le_one).1
  have y0 := sub_nonneg.mpr (cap_bounds Y a ha.le).2.2
  have z0 := sub_nonneg.mpr (cap_bounds Z a ha.le).2.2
  have H := local_envelope_nonpos pa pb ⟨p0,pp⟩ ⟨hw,pw⟩ ⟨y0,py⟩ ⟨z0,pz⟩ ⟨hd,pd⟩
  exact sharp_local_from_envelope X Y Z hX hY hZ
    ((by norm_num : (54:ℝ)/100 ≤ 540498589/1000000000).trans pa.1)
    (pa.2.trans (by norm_num))
    ((by norm_num : (72:ℝ)/100 ≤ 145200141/200000000).trans pb.1)
    (pb.2.trans (by norm_num))
    ((by norm_num : (17:ℝ)/100 ≤ 1769950275/10000000000).trans candidate_k_interval.1)
    (candidate_k_interval.2.trans (by norm_num))
    (pp.trans (by norm_num)) (pw.trans (by norm_num)) (py.trans (by norm_num)) (pz.trans (by norm_num)) H

#print axioms sharp_local_normalized_laws

end
end OrderValue
