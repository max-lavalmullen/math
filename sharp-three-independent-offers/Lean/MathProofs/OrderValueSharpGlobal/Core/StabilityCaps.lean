import MathProofs.OrderValueSharpGlobal.Core.StabilityPacket
import MathProofs.OrderValueSharpGlobal.Core.CapPackets
namespace SharpIntervals
open OrderValue

def capStabilityCore (C : CapsRegion) : Bool :=
  let E := capBoxes C
  stabilityPacket E.a E.b (sup zer E.p) (sup zer E.W) (sup zer E.Y) (sup zer E.Z) (sup zer E.D)

theorem capStabilityCore_sound {C : CapsRegion} {b ka kx ky kz kp ku kv : ℝ}
    (hb : Inside C.b b) (hka : Inside C.ka ka) (hkx : Inside C.kx kx)
    (hky : Inside C.ky ky) (hkz : Inside C.kz kz) (hkp : Inside C.kp kp)
    (hku : Inside C.ku ku) (hkv : Inside C.kv kv) :
    let a := b*ka
    let ba := b*(1-ka)
    let cb := 1-b
    let x := a*kx
    let y := a*ky
    let z := a*kz
    let dp := kp*min (min (a*(1-kx)) cb) ((ka*kx)*cb)
    let dv := kv*min (min (max 0 (b-z)) ba) (kz*ba)
    let p := x+dp
    let W := x-b*p
    let Y := a-y
    let Z := a-z
    let D := ba*kz-dv
    0 < a → a < b → b < 1 → 0 < a+Y-(b*p+W) →
    0 ≤ p → 0 ≤ W → 0 ≤ Y → 0 ≤ Z → 0 ≤ D →
    capStabilityCore C = true →
    replayExpr a b exactK p W Y Z D + ((1:ℝ)/2^40)*(p+W+Y+Z+D) +
      ((1:ℝ)/2^22)*(a-(8-exactK)/(16-9*exactK))^2 ≤ 0 := by
  dsimp only
  intro a0 ab b1 t3 p0 w0 y0 z0 d0 ok
  obtain ⟨a,b,_,_,_,p,_,_,y,z,w,d⟩ :=
    capBoxes_sound hb hka hkx hky hkz hkp hku hkv
  have p' := sup_sound inside_zer p
  have w' := sup_sound inside_zer w
  have y' := sup_sound inside_zer y
  have z' := sup_sound inside_zer z
  have d' := sup_sound inside_zer d
  rw [max_eq_right p0] at p'
  rw [max_eq_right w0] at w'
  rw [max_eq_right y0] at y'
  rw [max_eq_right z0] at z'
  rw [max_eq_right d0] at d'
  exact stabilityPacket_sound a b p' w' y' z' d' a0 ab b1 t3 ok

#print axioms capStabilityCore_sound
end SharpIntervals
