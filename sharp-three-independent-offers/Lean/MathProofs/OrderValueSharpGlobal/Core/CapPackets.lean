import MathProofs.OrderValueSharpGlobal.Core.SharpIntervals
import MathProofs.OrderValueSharpGlobal.Core.StrongEval
namespace SharpIntervals

structure CapsRegion where
  (b ka kx ky kz kp ku kv : B)

structure CapBoxes where
  (a b x y z p u v Y Z W D : B)

def capBoxes (C : CapsRegion) : CapBoxes :=
  let b := C.b
  let ka := C.ka
  let a := mul b ka
  let ba := mul b (sub uno ka)
  let cb := sub uno b
  let ca := sub uno a
  let x := mul a C.kx
  let y := mul a C.ky
  let z := mul a C.kz
  let dp := mul C.kp (inf (inf (mul a (sub uno C.kx)) cb) (mul (mul ka C.kx) cb))
  let du := mul C.ku (inf (inf (sup zer (sub b y)) ca) (mul C.ky ca))
  let dv := mul C.kv (inf (inf (sup zer (sub b z)) ba) (mul C.kz ba))
  let p := add x dp
  let u := add y du
  let v := add z dv
  let Y := mul a (sub uno C.ky)
  let Z := mul a (sub uno C.kz)
  let W := sub (mul x cb) (mul b dp)
  let D := sub (mul ba C.kz) dv
  ⟨a,b,x,y,z,p,u,v,Y,Z,W,D⟩

theorem capBoxes_sound {C : CapsRegion} {b ka kx ky kz kp ku kv : ℝ}
    (hb : Inside C.b b) (hka : Inside C.ka ka) (hkx : Inside C.kx kx)
    (hky : Inside C.ky ky) (hkz : Inside C.kz kz) (hkp : Inside C.kp kp)
    (hku : Inside C.ku ku) (hkv : Inside C.kv kv) :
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
    let E := capBoxes C
    Inside E.a a ∧ Inside E.b b ∧ Inside E.x x ∧ Inside E.y y ∧ Inside E.z z ∧
    Inside E.p (x+dp) ∧ Inside E.u (y+du) ∧ Inside E.v (z+dv) ∧
    Inside E.Y (a-y) ∧ Inside E.Z (a-z) ∧ Inside E.W (x-b*(x+dp)) ∧
    Inside E.D (ba*kz-dv) := by
  dsimp only [capBoxes]
  have aa := mul_sound hb hka
  have ba := mul_sound hb (sub_sound inside_uno hka)
  have cb := sub_sound inside_uno hb
  have ca := sub_sound inside_uno aa
  have x := mul_sound aa hkx
  have y := mul_sound aa hky
  have z := mul_sound aa hkz
  have dp := mul_sound hkp (inf_sound (inf_sound (mul_sound aa (sub_sound inside_uno hkx)) cb) (mul_sound (mul_sound hka hkx) cb))
  have du := mul_sound hku (inf_sound (inf_sound (sup_sound inside_zer (sub_sound hb y)) ca) (mul_sound hky ca))
  have dv := mul_sound hkv (inf_sound (inf_sound (sup_sound inside_zer (sub_sound hb z)) ba) (mul_sound hkz ba))
  refine ⟨aa,hb,x,y,z,add_sound x dp,add_sound y du,add_sound z dv,?_,?_,?_,sub_sound (mul_sound ba hkz) dv⟩
  · convert (mul_sound aa (sub_sound inside_uno hky)) using 1 <;> ring
  · convert (mul_sound aa (sub_sound inside_uno hkz)) using 1 <;> ring
  · convert (sub_sound (mul_sound x cb) (mul_sound hb dp)) using 1 <;> ring

theorem cap_D_identity {a b kz dv : ℝ} (ha : a ≠ 0) :
    b-(a*kz+dv)-(b/a)*(a-a*kz)=(b-a)*kz-dv := by
  field_simp [ha]
  ring

#print axioms capBoxes_sound
#print axioms cap_D_identity
end SharpIntervals
