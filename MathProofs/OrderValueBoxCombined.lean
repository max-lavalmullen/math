import Mathlib.Tactic

namespace OrderValueBox

structure Box where
  lo : ℚ
  hi : ℚ

def Holds (b : Box) (x : ℝ) : Prop := (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)

def plus (a b : Box) : Box := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Box) : Box := ⟨-a.hi, -a.lo⟩
def nilmax (a : Box) : Box := ⟨max 0 a.lo, max 0 a.hi⟩
def lowerMin (a b : Box) : Box := ⟨min a.lo b.lo, min a.hi b.hi⟩
def mul (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

lemma plus_holds {a b : Box} {x y : ℝ} (hx : Holds a x) (hy : Holds b y) :
    Holds (plus a b) (x+y) := by
  dsimp [Holds, plus] at *
  push_cast
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

lemma neg_holds {a : Box} {x : ℝ} (hx : Holds a x) : Holds (neg a) (-x) := by
  dsimp [Holds, neg] at *
  push_cast
  exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

lemma nilmax_holds {a : Box} {x : ℝ} (hx : Holds a x) : Holds (nilmax a) (max 0 x) := by
  dsimp [Holds, nilmax] at *
  exact_mod_cast (show _ from And.intro
    (max_le_max (le_refl (0:ℝ)) hx.1) (max_le_max (le_refl (0:ℝ)) hx.2))

lemma lowerMin_holds {a b : Box} {x y : ℝ} (hx : Holds a x) (hy : Holds b y) :
    Holds (lowerMin a b) (min x y) := by
  dsimp [Holds, lowerMin] at *
  exact_mod_cast (show _ from And.intro (min_le_min hx.1 hy.1) (min_le_min hx.2 hy.2))

lemma one_axis {a b x c : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    min (a*c) (b*c) ≤ x*c ∧ x*c ≤ max (a*c) (b*c) := by
  rcases le_total 0 c with hp | hn
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha hp),
      (mul_le_mul_of_nonneg_right hb hp).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb hn),
      (mul_le_mul_of_nonpos_right ha hn).trans (le_max_left _ _)⟩

lemma mul_holds {a b : Box} {x y : ℝ} (hx : Holds a x) (hy : Holds b y) :
    Holds (mul a b) (x*y) := by
  dsimp [Holds] at hx hy
  have h1 := one_axis hy.1 hy.2 (c := (a.lo:ℝ))
  have h2 := one_axis hy.1 hy.2 (c := (a.hi:ℝ))
  simp only [Holds, mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  have h := one_axis hx.1 hx.2 (c := y)
  simp only [mul_comm _ (a.lo:ℝ), mul_comm _ (a.hi:ℝ)] at h1 h2
  exact ⟨(min_le_min h1.1 h2.1).trans h.1, h.2.trans (max_le_max h1.2 h2.2)⟩

lemma split_holds {a : Box} {m : ℚ} {x : ℝ} (hx : Holds a x) :
    Holds ⟨a.lo,m⟩ x ∨ Holds ⟨m,a.hi⟩ x := by
  rcases le_total x (m:ℝ) with h | h
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨h,hx.2⟩

def cappedUpper (n d : ℚ) : ℚ := if 0 < d then min 1 (n / d) else 1

/-- Safe bound on a slope, even if the cell's denominator lower endpoint is zero. -/
lemma cappedUpper_sound {n d : ℚ} {e t s : ℝ} (h₁ : e ≤ (n : ℝ))
    (h₂ : (d : ℝ) ≤ t) (hs : 0 ≤ s) (hmax : s ≤ 1) (hm : t*s ≤ e) :
    s ≤ (cappedUpper n d : ℝ) := by
  unfold cappedUpper
  split_ifs with hd
  · rw [Rat.cast_min, Rat.cast_one, Rat.cast_div]
    refine le_min hmax ((le_div_iff₀ (by exact_mod_cast hd)).2 ?_)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right h₂ hs).trans (hm.trans h₁)
  · simpa using hmax

/-- The final comparison for a certified box; H₃ bounds three times the hidden value. -/
lemma comparison {H R j h : ℝ} (hJ : 12*(R-H) ≤ j) (hH : h ≤ 3*H)
    (hc : 47*j ≤ 12*h) : (47/50 : ℝ)*R ≤ H := by linarith

/-- The per-row part of the envelope bound. The variable r is the effective
    tent slope, so its product with the width is the expected tent. -/
lemma row_bound {m δ μ e s r width J H ml dl du μl el S W : ℝ}
    (hs : 0 ≤ s) (hsS : s ≤ S) (hr1 : r ≤ 1)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hre : δ*r ≤ e)
    (hwidth : 0 ≤ width) (hw : width ≤ W) (hJ : J = width*r)
    (hm : ml ≤ m) (hd : dl ≤ δ) (hdu : δ ≤ du) (hδ : 0 ≤ δ)
    (hμ : μl ≤ μ) (he : el ≤ e)
    (hH : m + max 0 (e-δ*s) ≤ H) (hHμ : μ ≤ H)
    {E D : ℚ} (hE : e ≤ (E : ℝ)) (hD : (D : ℝ) ≤ dl) :
    J ≤ W * min S (cappedUpper E D : ℝ) ∧
      max ml (max μl (ml + max 0 (el-du*S))) ≤ H := by
  have hSr : r ≤ S := hrs.trans hsS
  have h1 : r ≤ (cappedUpper E D : ℝ) :=
    cappedUpper_sound hE (hD.trans hd) hr hr1 hre
  have hprod : δ*s ≤ du*S :=
    mul_le_mul hdu hsS hs (hδ.trans hdu)
  refine ⟨?_, max_le ?_ (max_le (hμ.trans hHμ) ?_)⟩
  · rw [hJ]
    exact mul_le_mul hw (le_min hSr h1) hr (hwidth.trans hw)
  · exact hm.trans ((le_add_of_nonneg_right (le_max_left _ _)).trans hH)
  · exact (add_le_add hm (max_le_max (le_refl _) (sub_le_sub he hprod))).trans hH

def cut (b : Box) (z : ℚ) : Box := mul b ⟨z,z⟩

def maxabs (b : Box) : ℚ := max (-b.lo) b.hi

def upperRow (μ cap level lowerMean w z capspace gap rat k : Box) : ℚ × ℚ :=
  let supSlope := (mul k (lowerMin rat ⟨cappedUpper capspace.hi gap.lo,
      cappedUpper capspace.hi gap.lo⟩)).hi
  let δ := nilmax (plus lowerMean (neg (cut (plus w z) (1/2))))
  let midpoint := plus level δ
  let excess := nilmax (plus μ (neg cap))
  let width := min (maxabs (plus w (neg z))) lowerMean.hi
  let j := width * min supSlope (cappedUpper excess.hi δ.lo)
  let h := max midpoint.lo (max μ.lo (midpoint.lo + max 0 (excess.lo-δ.hi*supSlope)))
  (j,h)

def boxMargin (b ka kx ky kz kp ku kv : Box) : ℚ :=
  let one : Box := ⟨1,1⟩
  let a := mul b ka
  let ba := mul b (plus one (neg ka))
  let cb := plus one (neg b)
  let ca := plus one (neg a)
  let x := mul a kx
  let y := mul a ky
  let z := mul a kz
  let xs := mul a (plus one (neg kx))
  let ys := nilmax (plus b (neg y))
  let zs := nilmax (plus b (neg z))
  let xr := mul ka kx
  let p := plus x (mul kp (lowerMin (lowerMin xs cb) (mul xr cb)))
  let u := plus y (mul ku (lowerMin (lowerMin ys ca) (mul ky ca)))
  let v := plus z (mul kv (lowerMin (lowerMin zs ba) (mul kz ba)))
  let j₁ := upperRow a p one b u v xs cb xr kp
  let j₂ := upperRow b u one a p z ys ca ky ku
  let j₃ := upperRow one v b a x y zs ba kz kv
  12 * (j₁.2+j₂.2+j₃.2) - 47 * (j₁.1+j₂.1+j₃.1)
lemma upperRow_sound
    {bμ bcap blvl bmean bw bz bspace bgap brat bk : Box}
    {μ cap lvl loMean w z space gap rat k q r J H : ℝ}
    (tμ : Holds bμ μ) (tc : Holds bcap cap) (tl : Holds blvl lvl)
    (tm : Holds bmean loMean) (tw : Holds bw w) (tz : Holds bz z)
    (te : Holds bspace space) (tg : Holds bgap gap)
    (tt : Holds brat rat) (tk : Holds bk k)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hqr : q ≤ rat) (hqg : gap*q ≤ space)
    (hk : 0 ≤ k) (hk1 : k ≤ 1) (hr : 0 ≤ r) (hrs : r ≤ k*q)
    (hw : |w-z| ≤ loMean)
    (hJ : J = |w-z| * r)
    (hT : max 0 (loMean-(w+z)*(1/2))*r ≤ max 0 (μ-cap))
    (hH : lvl + max 0 (loMean-(w+z)*(1/2)) +
      max 0 (max 0 (μ-cap) - max 0 (loMean-(w+z)*(1/2))*(k*q)) ≤ H)
    (hHμ : μ ≤ H) :
    let result := upperRow bμ bcap blvl bmean bw bz bspace bgap brat bk
    J ≤ (result.1 : ℝ) ∧ (result.2 : ℝ) ≤ H := by
  dsimp only [upperRow]
  have Q := cappedUpper_sound te.2 tg.1 hq hq1 hqg
  have kk : Holds (lowerMin brat ⟨cappedUpper bspace.hi bgap.lo,
      cappedUpper bspace.hi bgap.lo⟩) (min rat (cappedUpper bspace.hi bgap.lo : ℝ)) :=
    lowerMin_holds tt ⟨le_rfl, le_rfl⟩
  have smax := (mul_holds tk kk).2
  have s_le := (mul_le_mul_of_nonneg_left (le_min hqr Q) hk).trans smax
  have tmid : Holds
      (nilmax (plus bmean (neg (cut (plus bw bz) (1/2)))))
      (max 0 (loMean-(w+z)*(1/2))) := by
    have hhalf : Holds ⟨(1/2 : ℚ), (1/2 : ℚ)⟩ (1/2 : ℝ) := by norm_num [Holds]
    simpa only [sub_eq_add_neg, cut] using
       nilmax_holds (plus_holds tm (neg_holds (mul_holds (plus_holds tw tz) hhalf)))
  have U := plus_holds tl tmid
  have E : Holds (nilmax (plus bμ (neg bcap))) (max 0 (μ-cap)) := by
    simpa only [sub_eq_add_neg] using nilmax_holds (plus_holds tμ (neg_holds tc))
  have V : Holds (plus bw (neg bz)) (w-z) := by
    simpa only [sub_eq_add_neg] using plus_holds tw (neg_holds tz)
  have W : |w-z| ≤ (min (maxabs (plus bw (neg bz))) bmean.hi : ℚ) := by
    rw [Rat.cast_min, maxabs, Rat.cast_max, Rat.cast_neg]
    exact le_min (abs_le.mpr
      ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa using V.1),
         V.2.trans (le_max_right _ _)⟩) (hw.trans tm.2)
  have rh : r ≤ 1 := hrs.trans (mul_le_one₀ hk1 hq hq1)
  have K := row_bound (mul_nonneg hk hq) s_le rh hr hrs hT (abs_nonneg _) W hJ
    U.1 tmid.1 tmid.2 (le_max_left _ _) tμ.1 E.1 hH hHμ E.2
    (le_refl _)
  simpa only [Rat.cast_mul, Rat.cast_min, Rat.cast_max, Rat.cast_add, Rat.cast_sub,
    Rat.cast_zero] using K

#print axioms upperRow_sound
#print axioms row_bound
#print axioms cappedUpper_sound
#print axioms comparison
#print axioms plus_holds
#print axioms neg_holds
#print axioms nilmax_holds
#print axioms lowerMin_holds
#print axioms mul_holds
#print axioms split_holds
end OrderValueBox

namespace OrderValueBox
/-- Hypotheses about the single-law continuation and effective tent slope. -/
structure RowHyp (μ cap lvl loMean w z space gap rat k q r J H : ℝ) : Prop where
  q0 : 0 ≤ q
  q1 : q ≤ 1
  qr : q ≤ rat
  qg : gap*q ≤ space
  k0 : 0 ≤ k
  k1 : k ≤ 1
  r0 : 0 ≤ r
  rs : r ≤ k*q
  width : |w-z| ≤ loMean
  tent : J = |w-z| * r
  limit : max 0 (loMean-(w+z)*(1/2))*r ≤ max 0 (μ-cap)
  stop : lvl + max 0 (loMean-(w+z)*(1/2)) +
      max 0 (max 0 (μ-cap) - max 0 (loMean-(w+z)*(1/2))*(k*q)) ≤ H
  mean : μ ≤ H

theorem envelopeBox
    {B Ka Kx Ky Kz Kp Ku Kv : Box} {b ka kx ky kz kp ku kv : ℝ}
    (hb : Holds B b) (hka : Holds Ka ka) (hkx : Holds Kx kx)
    (hky : Holds Ky ky) (hkz : Holds Kz kz) (hkp : Holds Kp kp)
    (hku : Holds Ku ku) (hkv : Holds Kv kv)
    (hc : 0 ≤ boxMargin B Ka Kx Ky Kz Kp Ku Kv)
    {q₁ q₂ q₃ r₁ r₂ r₃ J₁ J₂ J₃ H₁ H₂ H₃ H R : ℝ}
    (hH : H₁+H₂+H₃ = 3*H) (hJ : 12*(R-H) ≤ J₁+J₂+J₃) :
    let a := b*ka
    let ba := b*(1-ka)
    let cb := 1-b
    let ca := 1-a
    let x := a*kx
    let y := a*ky
    let z := a*kz
    let xs := a*(1-kx)
    let ys := max 0 (b-y)
    let zs := max 0 (b-z)
    let xr := ka*kx
    let p := x+kp*min (min xs cb) (xr*cb)
    let u := y+ku*min (min ys ca) (ky*ca)
    let v := z+kv*min (min zs ba) (kz*ba)
    RowHyp a p 1 b u v xs cb xr kp q₁ r₁ J₁ H₁ →
    RowHyp b u 1 a p z ys ca ky ku q₂ r₂ J₂ H₂ →
    RowHyp 1 v b a x y zs ba kz kv q₃ r₃ J₃ H₃ →
    (47/50 : ℝ)*R ≤ H := by
  dsimp only
  intro A D C
  have hOne : Holds ⟨1,1⟩ (1:ℝ) := by norm_num [Holds]
  have ha := mul_holds hb hka
  have hba := mul_holds hb (plus_holds hOne (neg_holds hka))
  have hcb := plus_holds hOne (neg_holds hb)
  have hca := plus_holds hOne (neg_holds ha)
  have hx := mul_holds ha hkx
  have hy := mul_holds ha hky
  have hz := mul_holds ha hkz
  have hxs := mul_holds ha (plus_holds hOne (neg_holds hkx))
  have hys := nilmax_holds (plus_holds hb (neg_holds hy))
  have hzs := nilmax_holds (plus_holds hb (neg_holds hz))
  have hxr := mul_holds hka hkx
  have hp := plus_holds hx (mul_holds hkp (lowerMin_holds (lowerMin_holds hxs hcb) (mul_holds hxr hcb)))
  have hu := plus_holds hy (mul_holds hku (lowerMin_holds (lowerMin_holds hys hca) (mul_holds hky hca)))
  have hv := plus_holds hz (mul_holds hkv (lowerMin_holds (lowerMin_holds hzs hba) (mul_holds hkz hba)))
  simp only [sub_eq_add_neg] at A D C
  have S₁ := upperRow_sound ha hp hOne hb hu hv hxs hcb hxr hkp
    A.q0 A.q1 A.qr A.qg A.k0 A.k1 A.r0 A.rs A.width A.tent A.limit A.stop A.mean
  have S₂ := upperRow_sound hb hu hOne ha hp hz hys hca hky hku
    D.q0 D.q1 D.qr D.qg D.k0 D.k1 D.r0 D.rs D.width D.tent D.limit D.stop D.mean
  have S₃ := upperRow_sound hOne hv hb ha hx hy hzs hba hkz hkv
    C.q0 C.q1 C.qr C.qg C.k0 C.k1 C.r0 C.rs C.width C.tent C.limit C.stop C.mean
  dsimp only at S₁ S₂ S₃
  have Z : (0:ℝ) ≤ (boxMargin B Ka Kx Ky Kz Kp Ku Kv : ℝ) := by exact_mod_cast hc
  dsimp only [boxMargin] at Z
  push_cast at Z
  have j := hJ.trans (add_le_add (add_le_add S₁.1 S₂.1) S₃.1)
  have h := (add_le_add (add_le_add S₁.2 S₂.2) S₃.2).trans (le_of_eq hH)
  exact comparison j h (by linarith only [Z])

#print axioms envelopeBox
end OrderValueBox
