import MathProofs.OrderValueTighterGeometry
namespace OrderValueDyadic
open OrderValueBox

theorem tightEnvelopeBox
    {N M : ℤ} (hN : 0<N) (hM : 0≤M)
    {B Ka Kx Ky Kz Kp Ku Kv : IB} {b ka kx ky kz kp ku kv : ℝ}
    (hb : DH B b) (hka : DH Ka ka) (hkx : DH Kx kx)
    (hky : DH Ky ky) (hkz : DH Kz kz) (hkp : DH Kp kp)
    (hku : DH Ku ku) (hkv : DH Kv kv)
    (hc : 0 ≤ tightMargin N M B Ka Kx Ky Kz Kp Ku Kv)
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
    u ≤ b → v ≤ b → p ≤ a → z ≤ a → x ≤ a → y ≤ a →
    RowHyp a p 1 b u v xs cb xr kp q₁ r₁ J₁ H₁ →
    RowHyp b u 1 a p z ys ca ky ku q₂ r₂ J₂ H₂ →
    RowHyp 1 v b a x y zs ba kz kv q₃ r₃ J₃ H₃ →
    (4*(N:ℝ)/(4*(N:ℝ)+(M:ℝ)))*R ≤ H := by
  dsimp only
  intro ub vb pa za xa ya A D C
  have hOne : DH ⟨S,S⟩ (1:ℝ) := by norm_num [DH,Holds,realBox]
  have ha := mul_sound hb hka
  have hba := mul_sound hb (add_sound hOne (neg_sound hka))
  have hcb := add_sound hOne (neg_sound hb)
  have hca := add_sound hOne (neg_sound ha)
  have hx := mul_sound ha hkx
  have hy := mul_sound ha hky
  have hz := mul_sound ha hkz
  have hxs := mul_sound ha (add_sound hOne (neg_sound hkx))
  have hys := maxZero_sound (add_sound hb (neg_sound hy))
  have hzs := maxZero_sound (add_sound hb (neg_sound hz))
  have hxr := mul_sound hka hkx
  have hp := add_sound hx (mul_sound hkp (min_sound (min_sound hxs hcb) (mul_sound hxr hcb)))
  have hu := add_sound hy (mul_sound hku (min_sound (min_sound hys hca) (mul_sound hky hca)))
  have hv := add_sound hz (mul_sound hkv (min_sound (min_sound hzs hba) (mul_sound hkz hba)))
  simp only [sub_eq_add_neg] at A D C
  have S₁ := tighterRow_sound ha hp hOne hb hu hv hxs hcb hxr hkp ub vb A
  have S₂ := tighterRow_sound hb hu hOne ha hp hz hys hca hky hku pa za D
  have S₃ := tighterRow_sound hOne hv hb ha hx hy hzs hba hkz hkv xa ya C
  dsimp only at S₁ S₂ S₃
  have Z : (0:ℝ) ≤ (scaled (tightMargin N M B Ka Kx Ky Kz Kp Ku Kv) : ℝ) := by
    have z : (0:ℚ) ≤ scaled (tightMargin N M B Ka Kx Ky Kz Kp Ku Kv) := by
      simpa only [scaled_zero] using scaled_mono hc
    exact_mod_cast z
  dsimp only [tightMargin] at Z
  rw [Int.sub_eq_add_neg,scaled_add,scaled_neg] at Z
  simp only [scaled,Int.cast_mul,Int.cast_add,Rat.cast_neg,Rat.cast_div,
    Rat.cast_intCast,Rat.cast_mul,Rat.cast_add] at Z
  have j := hJ.trans (add_le_add (add_le_add S₁.1 S₂.1) S₃.1)
  have h := (add_le_add (add_le_add S₁.2 S₂.2) S₃.2).trans (le_of_eq hH)
  change 12*(R-H) ≤ _ at j
  simp only [scaled,Rat.cast_div,Rat.cast_intCast] at j h
  have sp : (0:ℝ)<(S:ℝ) := by exact_mod_cast S_pos
  have n0 : (0:ℝ)<(N:ℝ) := by exact_mod_cast hN
  have m0 : (0:ℝ)≤(M:ℝ) := by exact_mod_cast hM
  have J := (le_div_iff₀ sp).mp (by simpa only [←add_div] using j)
  have Hh := (div_le_iff₀ sp).mp (by simpa only [←add_div] using h)
  have Z' := mul_le_mul_of_nonneg_right Z sp.le
  rw [add_mul,neg_mul,div_mul_cancel₀ _ sp.ne',div_mul_cancel₀ _ sp.ne'] at Z'
  have hh := mul_le_mul_of_nonneg_left Hh m0
  have jj := mul_le_mul_of_nonneg_left J n0.le
  have sum : 4*(N:ℝ)*R ≤ (4*(N:ℝ)+(M:ℝ))*H := by
    apply le_of_mul_le_mul_right _ sp
    nlinarith only [jj,hh,Z']
  have posD : 0<4*(N:ℝ)+(M:ℝ) := by linarith only [m0,n0]
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ posD).mpr (by simpa only [mul_comm H] using sum)

#print axioms tightEnvelopeBox
end OrderValueDyadic
