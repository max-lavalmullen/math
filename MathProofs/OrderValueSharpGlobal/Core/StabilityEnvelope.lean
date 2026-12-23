import MathProofs.OrderValueSharpGlobal.Core.SharpLocalActual
namespace OrderValue
noncomputable section
theorem sharp_stability_from_guarded_envelope {n m l : ℕ} (X : Law n) (Y : Law m) (Z : Law l)
    {a b k : ℝ} (hX : mu X = a) (hY : mu Y = b) (hZ : mu Z = 1)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hk : 0 ≤ k)
    (hGuards :
      let p := cap X 1
      let x := cap X b
      let y := cap Y a
      let z := cap Z a
      let e := k*(1-(p-x)/(1-b))/2-(p-x)/(1-b)
      let t₂ := (a-p+(a-z))/2
      let t₃ := (a+(a-y)-x)/2
      let τ := 1-((a-k/2*(a/2))/(1-a+a/2))/(2+k)
      p ≤ z ∧ x ≤ y ∧ 0 < t₂ ∧ 0 < t₃ ∧
        0 ≤ e ∧ e*t₂ ≤ a-p-(a-z) ∧ 0 ≤ τ ∧ τ ≤ 1)
    (hCert : replayExpr a b k (cap X 1) (cap X b-b*cap X 1)
      (a-cap Y a) (a-cap Z a) (b-cap Z b-(b/a)*(a-cap Z a)) +
      ((1:ℝ)/2^40)*(cap X 1+(cap X b-b*cap X 1)+(a-cap Y a)+(a-cap Z a)+(b-cap Z b-(b/a)*(a-cap Z a))) +
      ((1:ℝ)/2^22)*(a-(8-k)/(16-9*k))^2 ≤ 0) :
    12*(R3 X Y Z-H3 X Y Z)-k*(3*H3 X Y Z) +
      ((1:ℝ)/2^40)*(cap X 1+(cap X b-b*cap X 1)+(a-cap Y a)+(a-cap Z a)+(b-cap Z b-(b/a)*(a-cap Z a))) +
      ((1:ℝ)/2^22)*(a-(8-k)/(16-9*k))^2 ≤ 0 := by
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
  have q0 : 0 < q := by dsimp [q]; linarith
  have xW : b*p+W=x := by dsimp [W]; ring
  have VD : b*Zd/a+D=V := by dsimp [D,V]; ring
  obtain ⟨pz,xy,gt₂,gt₃,ge,gd,gw0,gw1⟩ := hGuards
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
  have g' : 12*(R3 X Y Z-H3 X Y Z)-k*(3*H3 X Y Z) ≤ replayExpr a b k p W Yd Zd D := by
    rw [eq]
    exact g
  change replayExpr a b k p W Yd Zd D + ((1:ℝ)/2^40)*(p+W+Yd+Zd+D) +
    ((1:ℝ)/2^22)*(a-(8-k)/(16-9*k))^2 ≤ 0 at hCert
  change 12*(R3 X Y Z-H3 X Y Z)-k*(3*H3 X Y Z) + ((1:ℝ)/2^40)*(p+W+Yd+Zd+D) +
    ((1:ℝ)/2^22)*(a-(8-k)/(16-9*k))^2 ≤ 0
  linarith only [g',hCert]

#print axioms sharp_stability_from_guarded_envelope

end
end OrderValue
