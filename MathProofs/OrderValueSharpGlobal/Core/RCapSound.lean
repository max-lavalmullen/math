import MathProofs.OrderValueSharpGlobal.Core.RCaps
namespace SharpIntervals
open OrderValue

set_option maxHeartbeats 4000000 in
theorem rInputs_sound {C : CapsRegion} {b ka kx ky kz kp ku kv : ℝ}
    (Hb : Inside C.b b) (Hka : Inside C.ka ka) (Hkx : Inside C.kx kx)
    (Hky : Inside C.ky ky) (Hkz : Inside C.kz kz) (Hkp : Inside C.kp kp)
    (Hku : Inside C.ku ku) (Hkv : Inside C.kv kv)
    (ha0 : 0 ≤ b*ka) (kz0 : 0 ≤ kz) (kz1 : kz ≤ 1)
    (ok : rGuards (rInputs C) = true) :
    let a := b*ka
    let ba := b*(1-ka)
    let cb := 1-b
    let ca := 1-a
    let x := a*kx
    let y := a*ky
    let z := a*kz
    let dp := kp*min (min (a*(1-kx)) cb) ((ka*kx)*cb)
    let du := ku*min (min (max 0 (b-y)) ca) (ky*ca)
    let dv := kv*min (min (max 0 (b-z)) ba) (kz*ba)
    let p := x+dp
    let u := y+du
    let v := z+dv
    let I := rInputs C
    Inside I.A a ∧ Inside I.b b ∧ Inside I.p p ∧ Inside I.E (b-u) ∧ Inside I.V (b-v) ∧
    Inside I.s ((p-x)/(1-b)) ∧ Inside I.S2 ((u-y)/(1-a)) ∧ Inside I.S3 ((v-z)/(b-a)) ∧
    Inside I.t2 (a-(p+z)/2) ∧ Inside I.t3 (a-(x+y)/2) ∧
    Inside I.d2 (z-p) ∧ Inside I.d3 (y-x) ∧ Inside I.dom (b-y) ∧
    Inside I.q (1-a) ∧ Inside I.loss (1-v) ∧ Inside I.gap (b-a) ∧ Inside I.cb (1-b) := by
  dsimp only
  have H := capBoxes_sound Hb Hka Hkx Hky Hkz Hkp Hku Hkv
  dsimp only at H
  obtain ⟨a,bb,x,y,z,p,u,v,Y,Z,_,_⟩ := H
  have bA := mul_sound bb (sub_sound inside_uno Hka)
  have cB := sub_sound inside_uno bb
  have cA := sub_sound inside_uno a
  have xa := mul_sound a (sub_sound inside_uno Hkx)
  have ya := sup_sound inside_zer (sub_sound bb y)
  have za := sup_sound inside_zer (sub_sound bb z)
  have xr := mul_sound Hka Hkx
  have dp := mul_sound Hkp (inf_sound (inf_sound xa cB) (mul_sound xr cB))
  have du := mul_sound Hku (inf_sound (inf_sound ya cA) (mul_sound Hky cA))
  have dv := mul_sound Hkv (inf_sound (inf_sound za bA) (mul_sound Hkz bA))
  simp only [rGuards,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
  obtain ⟨g0,c0,q0,_,_,_,_,_⟩ := ok
  have baP := inside_positive bA g0
  have cbP := inside_positive cB c0
  have caP := inside_positive cA q0
  have j := capBoxes C
  have hB := add_sound bA Y
  have hZ := add_sound bA Z
  have va := sub_sound bb v
  have ea := sub_sound bb u
  have e := cut_sound ea (by convert sub_sound hB du using 1 <;> ring)
  have vr := cut_sound va (by convert sub_sound hZ dv using 1 <;> ring)
  have d2 := sub_sound z p
  have d3a := sub_sound y x
  have d3b := mul_sound a (sub_sound Hky Hkx)
  have d3 := cut_sound d3a (by convert d3b using 1 <;> ring)
  have t2a := mul_sound (add_sound (sub_sound a p) Z) inside_haf
  have t3a := mul_sound (sub_sound (add_sound a Y) x) inside_haf
  have t2b := add_sound (mul_sound d2 inside_haf) Z
  have t3b := add_sound (mul_sound d3 inside_haf) Y
  have t2 := cut_sound t2a (by convert t2b using 1 <;> ring)
  have t3 := cut_sound t3a (by convert t3b using 1 <;> ring)
  have slo1 := div_sound dp cB c0
  have slo2 := div_sound du cA q0
  have slo3 := div_sound dv bA g0
  have s1b := mul_sound Hkp (inf_sound (div_sound (inf_sound xa cB) cB c0) xr)
  have s2b := mul_sound Hku (inf_sound (div_sound (inf_sound ya cA) cA q0) Hky)
  have s1 := cut_sound slo1 (by rw [increment_slope cbP]; exact s1b)
  have s2 := cut_sound slo2 (by rw [increment_slope caP]; exact s2b)
  have s3b := mul_sound Hkv Hkz
  have BA : b*(1-ka) = b-b*ka := by ring
  have hab : b*ka ≤ b := by linarith [baP]
  have e3 : kv*min (min (max 0 (b-(b*ka)*kz)) (b*(1-ka)))
    (kz*(b*(1-ka)))/(b*(1-ka))=kv*kz := by
    rw [BA,increment_third ha0 hab kz0 kz1,mul_div_assoc,mul_div_cancel_right₀]
    exact (BA ▸ baP).ne'
  have s3 := cut_sound slo3 (by rwa [e3])
  refine ⟨a,bb,p,e,vr,?_,?_,?_,?_,?_,d2,d3,?_,cA,?_,?_,cB⟩
  · convert s1 using 1 <;> ring
  · convert s2 using 1 <;> ring
  · convert s3 using 1 <;> ring
  · convert t2 using 1 <;> ring
  · convert t3 using 1 <;> ring
  · convert hB using 1 <;> ring
  · convert add_sound cB vr using 1 <;> ring
  · convert bA using 1 <;> ring

#print axioms rInputs_sound
end SharpIntervals
