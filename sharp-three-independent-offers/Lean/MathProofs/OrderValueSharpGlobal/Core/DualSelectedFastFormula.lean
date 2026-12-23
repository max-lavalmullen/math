import MathProofs.OrderValueSharpGlobal.Core.DualSelectedFastPacket
import MathProofs.OrderValueSharpGlobal.Core.DualRow
namespace SharpIntervals
open OrderValue OrderValueBox
noncomputable section

theorem dualSelectedFastReal_eq (b ka kx ky kz kp ku kv K al1 al2 al3 be1 be2 be3 : ℝ) :
    let a := b*ka
    let x := a*kx
    let y := a*ky
    let z := a*kz
    let p := x+kp*min (min (a*(1-kx)) (1-b)) (ka*kx*(1-b))
    let u := y+ku*min (min (max 0 (b-y)) (1-a)) (ky*(1-a))
    let v := z+kv*min (min (max 0 (b-z)) (b*(1-ka))) (kz*(b*(1-ka)))
    dualSelectedFastReal b ka kx ky kz kp ku kv K al1 al2 al3 be1 be2 be3 =
      dualRow a p 1 b u v (dualCut (ka*kx) (1-b) (a*(1-kx)) kp be1) al1 K+
      dualRow b u 1 a p z (dualCut ky (1-a) (max 0 (b-y)) ku be2) al2 K+
      dualRow 1 v b a x y (dualCut kz (b*(1-ka)) (max 0 (b-z)) kv be3) al3 K := by
  dsimp only [dualSelectedFastReal,dualRow,dualCut]
  simp only [div_one]
  rw [mul_comm kp (min (min (b*ka*(1-kx)) (1-b)) (ka*kx*(1-b))),
    mul_comm ku (min (min (max 0 (b-b*ka*ky)) (1-b*ka)) (ky*(1-b*ka))),
    mul_comm kv (min (min (max 0 (b-b*ka*kz)) (b*(1-ka))) (kz*(b*(1-ka))))]

theorem dualSelectedFastCheck_row_bound {C : EightBox} {M : DualMultipliers} {b ka kx ky kz kp ku kv : ℝ}
    (hb : Inside C.b b) (hka : Inside C.ka ka) (hkx : Inside C.kx kx)
    (hky : Inside C.ky ky) (hkz : Inside C.kz kz) (hkp : Inside C.kp kp)
    (hku : Inside C.ku ku) (hkv : Inside C.kv kv) (ok : dualSelectedFastCheck C M=true)
    {q1 q2 q3 r1 r2 r3 J1 J2 J3 H1 H2 H3 H R : ℝ}
    (hH : H1+H2+H3=3*H) (hJ : 12*(R-H)≤J1+J2+J3) :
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
    RowHyp a p 1 b u v xs cb xr kp q1 r1 J1 H1 →
    RowHyp b u 1 a p z ys ca ky ku q2 r2 J2 H2 →
    RowHyp 1 v b a x y zs ba kz kv q3 r3 J3 H3 →
    12*(R-H)-((1769950275:ℝ)/10000000000)*(3*H)≤0 := by
  dsimp only
  intro A B D
  have K : 0≤(1769950275:ℝ)/10000000000 := by norm_num
  have hA (n : Nat) : 0≤(n:ℝ)/16 := by positivity
  have hB (n : Nat) : 0≤(n:ℝ)/4 := by positivity
  have L := dualRows_sound A B D (hA M.al1) (hA M.al2) (hA M.al3)
    (hB M.be1) (hB M.be2) (hB M.be3) K hH hJ
  have F := dualSelectedFastCheck_sound hb hka hkx hky hkz hkp hku hkv ok
  rw [dualSelectedFastReal_eq] at F
  exact L.trans F

#print axioms dualSelectedFastReal_eq
#print axioms dualSelectedFastCheck_row_bound
end
end SharpIntervals
