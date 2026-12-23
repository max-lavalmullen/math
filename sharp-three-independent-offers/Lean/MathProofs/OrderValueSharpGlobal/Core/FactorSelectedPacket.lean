import MathProofs.OrderValueSharpGlobal.Core.FactorSelectedExpr
import MathProofs.OrderValueSharpGlobal.Core.DualSelectedPacket
namespace SharpIntervals
open OrderValue
structure StopChoices where
  (c1 c2 c3 : Nat)
def factorSelectedEval0 (C : EightBox) (M : DualMultipliers) (Z : StopChoices) : DBand := factorSelectedEval Z.c1 Z.c2 Z.c3 (dconst (centerMid C.b)) (dconst (centerMid C.ka)) (dconst (centerMid C.kx)) (dconst (centerMid C.ky)) (dconst (centerMid C.kz)) (dconst (centerMid C.kp)) (dconst (centerMid C.ku)) (dconst (centerMid C.kv)) (dconst centerK) (dconst (alphaBand M.al1)) (dconst (alphaBand M.al2)) (dconst (alphaBand M.al3)) (dconst (betaBand M.be1)) (dconst (betaBand M.be2)) (dconst (betaBand M.be3))
def factorSelectedEval1 (C : EightBox) (M : DualMultipliers) (Z : StopChoices) : DBand := factorSelectedEval Z.c1 Z.c2 Z.c3 (dconst (centerMid C.b)) (dconst (centerMid C.ka)) (dconst (centerMid C.kx)) (dconst (centerMid C.ky)) (dconst (centerMid C.kz)) (dconst (centerMid C.kp)) (dconst (centerMid C.ku)) (dvar C.kv) (dconst centerK) (dconst (alphaBand M.al1)) (dconst (alphaBand M.al2)) (dconst (alphaBand M.al3)) (dconst (betaBand M.be1)) (dconst (betaBand M.be2)) (dconst (betaBand M.be3))
def factorSelectedEval2 (C : EightBox) (M : DualMultipliers) (Z : StopChoices) : DBand := factorSelectedEval Z.c1 Z.c2 Z.c3 (dconst (centerMid C.b)) (dconst (centerMid C.ka)) (dconst (centerMid C.kx)) (dconst (centerMid C.ky)) (dconst (centerMid C.kz)) (dconst (centerMid C.kp)) (dvar C.ku) (dconst C.kv) (dconst centerK) (dconst (alphaBand M.al1)) (dconst (alphaBand M.al2)) (dconst (alphaBand M.al3)) (dconst (betaBand M.be1)) (dconst (betaBand M.be2)) (dconst (betaBand M.be3))
def factorSelectedEval3 (C : EightBox) (M : DualMultipliers) (Z : StopChoices) : DBand := factorSelectedEval Z.c1 Z.c2 Z.c3 (dconst (centerMid C.b)) (dconst (centerMid C.ka)) (dconst (centerMid C.kx)) (dconst (centerMid C.ky)) (dconst (centerMid C.kz)) (dvar C.kp) (dconst C.ku) (dconst C.kv) (dconst centerK) (dconst (alphaBand M.al1)) (dconst (alphaBand M.al2)) (dconst (alphaBand M.al3)) (dconst (betaBand M.be1)) (dconst (betaBand M.be2)) (dconst (betaBand M.be3))
def factorSelectedEval4 (C : EightBox) (M : DualMultipliers) (Z : StopChoices) : DBand := factorSelectedEval Z.c1 Z.c2 Z.c3 (dconst (centerMid C.b)) (dconst (centerMid C.ka)) (dconst (centerMid C.kx)) (dconst (centerMid C.ky)) (dvar C.kz) (dconst C.kp) (dconst C.ku) (dconst C.kv) (dconst centerK) (dconst (alphaBand M.al1)) (dconst (alphaBand M.al2)) (dconst (alphaBand M.al3)) (dconst (betaBand M.be1)) (dconst (betaBand M.be2)) (dconst (betaBand M.be3))
def factorSelectedEval5 (C : EightBox) (M : DualMultipliers) (Z : StopChoices) : DBand := factorSelectedEval Z.c1 Z.c2 Z.c3 (dconst (centerMid C.b)) (dconst (centerMid C.ka)) (dconst (centerMid C.kx)) (dvar C.ky) (dconst C.kz) (dconst C.kp) (dconst C.ku) (dconst C.kv) (dconst centerK) (dconst (alphaBand M.al1)) (dconst (alphaBand M.al2)) (dconst (alphaBand M.al3)) (dconst (betaBand M.be1)) (dconst (betaBand M.be2)) (dconst (betaBand M.be3))
def factorSelectedEval6 (C : EightBox) (M : DualMultipliers) (Z : StopChoices) : DBand := factorSelectedEval Z.c1 Z.c2 Z.c3 (dconst (centerMid C.b)) (dconst (centerMid C.ka)) (dvar C.kx) (dconst C.ky) (dconst C.kz) (dconst C.kp) (dconst C.ku) (dconst C.kv) (dconst centerK) (dconst (alphaBand M.al1)) (dconst (alphaBand M.al2)) (dconst (alphaBand M.al3)) (dconst (betaBand M.be1)) (dconst (betaBand M.be2)) (dconst (betaBand M.be3))
def factorSelectedEval7 (C : EightBox) (M : DualMultipliers) (Z : StopChoices) : DBand := factorSelectedEval Z.c1 Z.c2 Z.c3 (dconst (centerMid C.b)) (dvar C.ka) (dconst C.kx) (dconst C.ky) (dconst C.kz) (dconst C.kp) (dconst C.ku) (dconst C.kv) (dconst centerK) (dconst (alphaBand M.al1)) (dconst (alphaBand M.al2)) (dconst (alphaBand M.al3)) (dconst (betaBand M.be1)) (dconst (betaBand M.be2)) (dconst (betaBand M.be3))
def factorSelectedEval8 (C : EightBox) (M : DualMultipliers) (Z : StopChoices) : DBand := factorSelectedEval Z.c1 Z.c2 Z.c3 (dvar C.b) (dconst C.ka) (dconst C.kx) (dconst C.ky) (dconst C.kz) (dconst C.kp) (dconst C.ku) (dconst C.kv) (dconst centerK) (dconst (alphaBand M.al1)) (dconst (alphaBand M.al2)) (dconst (alphaBand M.al3)) (dconst (betaBand M.be1)) (dconst (betaBand M.be2)) (dconst (betaBand M.be3))
def factorSelectedMargin (C : EightBox) (M : DualMultipliers) (Z : StopChoices) : B :=
  let a0 := (factorSelectedEval0 C M Z).v
  let a1 := add a0 (mul (sub C.kv (centerMid C.kv)) (factorSelectedEval1 C M Z).d)
  let a2 := add a1 (mul (sub C.ku (centerMid C.ku)) (factorSelectedEval2 C M Z).d)
  let a3 := add a2 (mul (sub C.kp (centerMid C.kp)) (factorSelectedEval3 C M Z).d)
  let a4 := add a3 (mul (sub C.kz (centerMid C.kz)) (factorSelectedEval4 C M Z).d)
  let a5 := add a4 (mul (sub C.ky (centerMid C.ky)) (factorSelectedEval5 C M Z).d)
  let a6 := add a5 (mul (sub C.kx (centerMid C.kx)) (factorSelectedEval6 C M Z).d)
  let a7 := add a6 (mul (sub C.ka (centerMid C.ka)) (factorSelectedEval7 C M Z).d)
  let a8 := add a7 (mul (sub C.b (centerMid C.b)) (factorSelectedEval8 C M Z).d)
  a8
def factorSelectedCheck (C : EightBox) (M : DualMultipliers) (Z : StopChoices) : Bool := decide ((factorSelectedMargin C M Z).hi ≤ 0)
set_option maxHeartbeats 50000000 in
theorem factorSelectedCheck_sound {C : EightBox} {M : DualMultipliers} {Z : StopChoices} {b ka kx ky kz kp ku kv : ℝ}
    (h_b : Inside C.b b)
    (h_ka : Inside C.ka ka)
    (h_kx : Inside C.kx kx)
    (h_ky : Inside C.ky ky)
    (h_kz : Inside C.kz kz)
    (h_kp : Inside C.kp kp)
    (h_ku : Inside C.ku ku)
    (h_kv : Inside C.kv kv)
    (ok : factorSelectedCheck C M Z = true) :
    factorSelectedReal Z.c1 Z.c2 Z.c3 b ka kx ky kz kp ku kv (1769950275/10000000000:ℝ) ((M.al1:ℝ)/16) ((M.al2:ℝ)/16) ((M.al3:ℝ)/16) ((M.be1:ℝ)/4) ((M.be2:ℝ)/4) ((M.be3:ℝ)/4) ≤ 0 := by
  simp only [factorSelectedCheck,decide_eq_true_eq] at ok
  let m_b := val ((C.b.lo+C.b.hi)/2)
  have p_b : Inside C.b m_b := center_mid_inside h_b
  have q_b : Inside (centerMid C.b) m_b := center_mid_point C.b
  let m_ka := val ((C.ka.lo+C.ka.hi)/2)
  have p_ka : Inside C.ka m_ka := center_mid_inside h_ka
  have q_ka : Inside (centerMid C.ka) m_ka := center_mid_point C.ka
  let m_kx := val ((C.kx.lo+C.kx.hi)/2)
  have p_kx : Inside C.kx m_kx := center_mid_inside h_kx
  have q_kx : Inside (centerMid C.kx) m_kx := center_mid_point C.kx
  let m_ky := val ((C.ky.lo+C.ky.hi)/2)
  have p_ky : Inside C.ky m_ky := center_mid_inside h_ky
  have q_ky : Inside (centerMid C.ky) m_ky := center_mid_point C.ky
  let m_kz := val ((C.kz.lo+C.kz.hi)/2)
  have p_kz : Inside C.kz m_kz := center_mid_inside h_kz
  have q_kz : Inside (centerMid C.kz) m_kz := center_mid_point C.kz
  let m_kp := val ((C.kp.lo+C.kp.hi)/2)
  have p_kp : Inside C.kp m_kp := center_mid_inside h_kp
  have q_kp : Inside (centerMid C.kp) m_kp := center_mid_point C.kp
  let m_ku := val ((C.ku.lo+C.ku.hi)/2)
  have p_ku : Inside C.ku m_ku := center_mid_inside h_ku
  have q_ku : Inside (centerMid C.ku) m_ku := center_mid_point C.ku
  let m_kv := val ((C.kv.lo+C.kv.hi)/2)
  have p_kv : Inside C.kv m_kv := center_mid_inside h_kv
  have q_kv : Inside (centerMid C.kv) m_kv := center_mid_point C.kv
  have u0 := (factorSelectedEval_good Z.c1 Z.c2 Z.c3 (dconst_good (h:=0) q_b) (dconst_good (h:=0) q_ka) (dconst_good (h:=0) q_kx) (dconst_good (h:=0) q_ky) (dconst_good (h:=0) q_kz) (dconst_good (h:=0) q_kp) (dconst_good (h:=0) q_ku) (dconst_good (h:=0) q_kv) (dconst_good (h:=0) centerK_inside) (dconst_good (h:=0) (alphaInside M.al1)) (dconst_good (h:=0) (alphaInside M.al2)) (dconst_good (h:=0) (alphaInside M.al3)) (dconst_good (h:=0) (betaInside M.be1)) (dconst_good (h:=0) (betaInside M.be2)) (dconst_good (h:=0) (betaInside M.be3))).1
  change Inside (factorSelectedEval0 C M Z).v _ at u0
  have u1 := dstep_enclose (factorSelectedEval_good Z.c1 Z.c2 Z.c3 (dconst_good (h:=(kv-m_kv)) q_b) (dconst_good (h:=(kv-m_kv)) q_ka) (dconst_good (h:=(kv-m_kv)) q_kx) (dconst_good (h:=(kv-m_kv)) q_ky) (dconst_good (h:=(kv-m_kv)) q_kz) (dconst_good (h:=(kv-m_kv)) q_kp) (dconst_good (h:=(kv-m_kv)) q_ku) (dvar_good p_kv h_kv rfl) (dconst_good (h:=(kv-m_kv)) centerK_inside) (dconst_good (h:=(kv-m_kv)) (alphaInside M.al1)) (dconst_good (h:=(kv-m_kv)) (alphaInside M.al2)) (dconst_good (h:=(kv-m_kv)) (alphaInside M.al3)) (dconst_good (h:=(kv-m_kv)) (betaInside M.be1)) (dconst_good (h:=(kv-m_kv)) (betaInside M.be2)) (dconst_good (h:=(kv-m_kv)) (betaInside M.be3))) (sub_sound h_kv q_kv)
  change Inside (mul (sub C.kv (centerMid C.kv)) (factorSelectedEval1 C M Z).d) _ at u1
  have u2 := dstep_enclose (factorSelectedEval_good Z.c1 Z.c2 Z.c3 (dconst_good (h:=(ku-m_ku)) q_b) (dconst_good (h:=(ku-m_ku)) q_ka) (dconst_good (h:=(ku-m_ku)) q_kx) (dconst_good (h:=(ku-m_ku)) q_ky) (dconst_good (h:=(ku-m_ku)) q_kz) (dconst_good (h:=(ku-m_ku)) q_kp) (dvar_good p_ku h_ku rfl) (dconst_good (h:=(ku-m_ku)) h_kv) (dconst_good (h:=(ku-m_ku)) centerK_inside) (dconst_good (h:=(ku-m_ku)) (alphaInside M.al1)) (dconst_good (h:=(ku-m_ku)) (alphaInside M.al2)) (dconst_good (h:=(ku-m_ku)) (alphaInside M.al3)) (dconst_good (h:=(ku-m_ku)) (betaInside M.be1)) (dconst_good (h:=(ku-m_ku)) (betaInside M.be2)) (dconst_good (h:=(ku-m_ku)) (betaInside M.be3))) (sub_sound h_ku q_ku)
  change Inside (mul (sub C.ku (centerMid C.ku)) (factorSelectedEval2 C M Z).d) _ at u2
  have u3 := dstep_enclose (factorSelectedEval_good Z.c1 Z.c2 Z.c3 (dconst_good (h:=(kp-m_kp)) q_b) (dconst_good (h:=(kp-m_kp)) q_ka) (dconst_good (h:=(kp-m_kp)) q_kx) (dconst_good (h:=(kp-m_kp)) q_ky) (dconst_good (h:=(kp-m_kp)) q_kz) (dvar_good p_kp h_kp rfl) (dconst_good (h:=(kp-m_kp)) h_ku) (dconst_good (h:=(kp-m_kp)) h_kv) (dconst_good (h:=(kp-m_kp)) centerK_inside) (dconst_good (h:=(kp-m_kp)) (alphaInside M.al1)) (dconst_good (h:=(kp-m_kp)) (alphaInside M.al2)) (dconst_good (h:=(kp-m_kp)) (alphaInside M.al3)) (dconst_good (h:=(kp-m_kp)) (betaInside M.be1)) (dconst_good (h:=(kp-m_kp)) (betaInside M.be2)) (dconst_good (h:=(kp-m_kp)) (betaInside M.be3))) (sub_sound h_kp q_kp)
  change Inside (mul (sub C.kp (centerMid C.kp)) (factorSelectedEval3 C M Z).d) _ at u3
  have u4 := dstep_enclose (factorSelectedEval_good Z.c1 Z.c2 Z.c3 (dconst_good (h:=(kz-m_kz)) q_b) (dconst_good (h:=(kz-m_kz)) q_ka) (dconst_good (h:=(kz-m_kz)) q_kx) (dconst_good (h:=(kz-m_kz)) q_ky) (dvar_good p_kz h_kz rfl) (dconst_good (h:=(kz-m_kz)) h_kp) (dconst_good (h:=(kz-m_kz)) h_ku) (dconst_good (h:=(kz-m_kz)) h_kv) (dconst_good (h:=(kz-m_kz)) centerK_inside) (dconst_good (h:=(kz-m_kz)) (alphaInside M.al1)) (dconst_good (h:=(kz-m_kz)) (alphaInside M.al2)) (dconst_good (h:=(kz-m_kz)) (alphaInside M.al3)) (dconst_good (h:=(kz-m_kz)) (betaInside M.be1)) (dconst_good (h:=(kz-m_kz)) (betaInside M.be2)) (dconst_good (h:=(kz-m_kz)) (betaInside M.be3))) (sub_sound h_kz q_kz)
  change Inside (mul (sub C.kz (centerMid C.kz)) (factorSelectedEval4 C M Z).d) _ at u4
  have u5 := dstep_enclose (factorSelectedEval_good Z.c1 Z.c2 Z.c3 (dconst_good (h:=(ky-m_ky)) q_b) (dconst_good (h:=(ky-m_ky)) q_ka) (dconst_good (h:=(ky-m_ky)) q_kx) (dvar_good p_ky h_ky rfl) (dconst_good (h:=(ky-m_ky)) h_kz) (dconst_good (h:=(ky-m_ky)) h_kp) (dconst_good (h:=(ky-m_ky)) h_ku) (dconst_good (h:=(ky-m_ky)) h_kv) (dconst_good (h:=(ky-m_ky)) centerK_inside) (dconst_good (h:=(ky-m_ky)) (alphaInside M.al1)) (dconst_good (h:=(ky-m_ky)) (alphaInside M.al2)) (dconst_good (h:=(ky-m_ky)) (alphaInside M.al3)) (dconst_good (h:=(ky-m_ky)) (betaInside M.be1)) (dconst_good (h:=(ky-m_ky)) (betaInside M.be2)) (dconst_good (h:=(ky-m_ky)) (betaInside M.be3))) (sub_sound h_ky q_ky)
  change Inside (mul (sub C.ky (centerMid C.ky)) (factorSelectedEval5 C M Z).d) _ at u5
  have u6 := dstep_enclose (factorSelectedEval_good Z.c1 Z.c2 Z.c3 (dconst_good (h:=(kx-m_kx)) q_b) (dconst_good (h:=(kx-m_kx)) q_ka) (dvar_good p_kx h_kx rfl) (dconst_good (h:=(kx-m_kx)) h_ky) (dconst_good (h:=(kx-m_kx)) h_kz) (dconst_good (h:=(kx-m_kx)) h_kp) (dconst_good (h:=(kx-m_kx)) h_ku) (dconst_good (h:=(kx-m_kx)) h_kv) (dconst_good (h:=(kx-m_kx)) centerK_inside) (dconst_good (h:=(kx-m_kx)) (alphaInside M.al1)) (dconst_good (h:=(kx-m_kx)) (alphaInside M.al2)) (dconst_good (h:=(kx-m_kx)) (alphaInside M.al3)) (dconst_good (h:=(kx-m_kx)) (betaInside M.be1)) (dconst_good (h:=(kx-m_kx)) (betaInside M.be2)) (dconst_good (h:=(kx-m_kx)) (betaInside M.be3))) (sub_sound h_kx q_kx)
  change Inside (mul (sub C.kx (centerMid C.kx)) (factorSelectedEval6 C M Z).d) _ at u6
  have u7 := dstep_enclose (factorSelectedEval_good Z.c1 Z.c2 Z.c3 (dconst_good (h:=(ka-m_ka)) q_b) (dvar_good p_ka h_ka rfl) (dconst_good (h:=(ka-m_ka)) h_kx) (dconst_good (h:=(ka-m_ka)) h_ky) (dconst_good (h:=(ka-m_ka)) h_kz) (dconst_good (h:=(ka-m_ka)) h_kp) (dconst_good (h:=(ka-m_ka)) h_ku) (dconst_good (h:=(ka-m_ka)) h_kv) (dconst_good (h:=(ka-m_ka)) centerK_inside) (dconst_good (h:=(ka-m_ka)) (alphaInside M.al1)) (dconst_good (h:=(ka-m_ka)) (alphaInside M.al2)) (dconst_good (h:=(ka-m_ka)) (alphaInside M.al3)) (dconst_good (h:=(ka-m_ka)) (betaInside M.be1)) (dconst_good (h:=(ka-m_ka)) (betaInside M.be2)) (dconst_good (h:=(ka-m_ka)) (betaInside M.be3))) (sub_sound h_ka q_ka)
  change Inside (mul (sub C.ka (centerMid C.ka)) (factorSelectedEval7 C M Z).d) _ at u7
  have u8 := dstep_enclose (factorSelectedEval_good Z.c1 Z.c2 Z.c3 (dvar_good p_b h_b rfl) (dconst_good (h:=(b-m_b)) h_ka) (dconst_good (h:=(b-m_b)) h_kx) (dconst_good (h:=(b-m_b)) h_ky) (dconst_good (h:=(b-m_b)) h_kz) (dconst_good (h:=(b-m_b)) h_kp) (dconst_good (h:=(b-m_b)) h_ku) (dconst_good (h:=(b-m_b)) h_kv) (dconst_good (h:=(b-m_b)) centerK_inside) (dconst_good (h:=(b-m_b)) (alphaInside M.al1)) (dconst_good (h:=(b-m_b)) (alphaInside M.al2)) (dconst_good (h:=(b-m_b)) (alphaInside M.al3)) (dconst_good (h:=(b-m_b)) (betaInside M.be1)) (dconst_good (h:=(b-m_b)) (betaInside M.be2)) (dconst_good (h:=(b-m_b)) (betaInside M.be3))) (sub_sound h_b q_b)
  change Inside (mul (sub C.b (centerMid C.b)) (factorSelectedEval8 C M Z).d) _ at u8
  have U := (add_sound (add_sound (add_sound (add_sound (add_sound (add_sound (add_sound (add_sound u0 u1) u2) u3) u4) u5) u6) u7) u8)
  have H := U.2.trans (val_mon ok)
  change _ ≤ val 0 at H
  have z : val 0 = 0 := by simp [val]
  rw [z] at H
  linarith only [H]

#print axioms factorSelectedCheck_sound
end SharpIntervals
