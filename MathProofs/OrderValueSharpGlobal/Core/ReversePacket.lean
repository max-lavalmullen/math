import MathProofs.OrderValueSharpGlobal.Core.PathPacket
namespace SharpIntervals
open OrderValue
def reverseEval0 (C : SixBox) : DBand := reparamEval0 C
def reverseEval1 (C : SixBox) : DBand := reparamDualEval (dconst (centerMid C.b)) (dconst (centerMid C.ka)) (dconst (centerMid C.kx)) (dconst (centerMid C.ky)) (dconst (centerMid C.kz)) (dvar C.kp) (dconst centerK)
def reverseEval2 (C : SixBox) : DBand := reparamDualEval (dconst (centerMid C.b)) (dconst (centerMid C.ka)) (dconst (centerMid C.kx)) (dconst (centerMid C.ky)) (dvar C.kz) (dconst C.kp) (dconst centerK)
def reverseEval3 (C : SixBox) : DBand := reparamDualEval (dconst (centerMid C.b)) (dconst (centerMid C.ka)) (dconst (centerMid C.kx)) (dvar C.ky) (dconst C.kz) (dconst C.kp) (dconst centerK)
def reverseEval4 (C : SixBox) : DBand := reparamDualEval (dconst (centerMid C.b)) (dconst (centerMid C.ka)) (dvar C.kx) (dconst C.ky) (dconst C.kz) (dconst C.kp) (dconst centerK)
def reverseEval5 (C : SixBox) : DBand := reparamDualEval (dconst (centerMid C.b)) (dvar C.ka) (dconst C.kx) (dconst C.ky) (dconst C.kz) (dconst C.kp) (dconst centerK)
def reverseEval6 (C : SixBox) : DBand := reparamDualEval (dvar C.b) (dconst C.ka) (dconst C.kx) (dconst C.ky) (dconst C.kz) (dconst C.kp) (dconst centerK)
def reverseGuard (C : SixBox) : Bool :=
  decide (reparamDualGuards (dconst (centerMid C.b)) (dconst (centerMid C.ka)) (dconst (centerMid C.kx)) (dconst (centerMid C.ky)) (dconst (centerMid C.kz)) (dconst (centerMid C.kp)) (dconst centerK)) &&
  decide (reparamDualGuards (dconst (centerMid C.b)) (dconst (centerMid C.ka)) (dconst (centerMid C.kx)) (dconst (centerMid C.ky)) (dconst (centerMid C.kz)) (dvar C.kp) (dconst centerK)) &&
  decide (reparamDualGuards (dconst (centerMid C.b)) (dconst (centerMid C.ka)) (dconst (centerMid C.kx)) (dconst (centerMid C.ky)) (dvar C.kz) (dconst C.kp) (dconst centerK)) &&
  decide (reparamDualGuards (dconst (centerMid C.b)) (dconst (centerMid C.ka)) (dconst (centerMid C.kx)) (dvar C.ky) (dconst C.kz) (dconst C.kp) (dconst centerK)) &&
  decide (reparamDualGuards (dconst (centerMid C.b)) (dconst (centerMid C.ka)) (dvar C.kx) (dconst C.ky) (dconst C.kz) (dconst C.kp) (dconst centerK)) &&
  decide (reparamDualGuards (dconst (centerMid C.b)) (dvar C.ka) (dconst C.kx) (dconst C.ky) (dconst C.kz) (dconst C.kp) (dconst centerK)) &&
  decide (reparamDualGuards (dvar C.b) (dconst C.ka) (dconst C.kx) (dconst C.ky) (dconst C.kz) (dconst C.kp) (dconst centerK))
def reverseMargin (C : SixBox) : B :=
  let a0 := (reverseEval0 C).v
  let a1 := add a0 (mul (sub C.kp (centerMid C.kp)) (reverseEval1 C).d)
  let a2 := add a1 (mul (sub C.kz (centerMid C.kz)) (reverseEval2 C).d)
  let a3 := add a2 (mul (sub C.ky (centerMid C.ky)) (reverseEval3 C).d)
  let a4 := add a3 (mul (sub C.kx (centerMid C.kx)) (reverseEval4 C).d)
  let a5 := add a4 (mul (sub C.ka (centerMid C.ka)) (reverseEval5 C).d)
  let a6 := add a5 (mul (sub C.b (centerMid C.b)) (reverseEval6 C).d)
  a6
def reverseCheck (C : SixBox) : Bool := reverseGuard C && decide ((reverseMargin C).hi ≤ 0)

set_option maxHeartbeats 30000000 in
theorem reverseCheck_sound {C : SixBox} {b ka kx ky kz kp : ℝ}
    (h_b : Inside C.b b)
    (h_ka : Inside C.ka ka)
    (h_kx : Inside C.kx kx)
    (h_ky : Inside C.ky ky)
    (h_kz : Inside C.kz kz)
    (h_kp : Inside C.kp kp)
    (ok : reverseCheck C = true) :
    reparamDualReal b ka kx ky kz kp (1769950275/10000000000:ℝ) ≤ 0 := by
  simp only [reverseCheck,reverseGuard,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨g0,g1⟩,g2⟩,g3⟩,g4⟩,g5⟩,g6⟩,hmargin⟩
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
  have u0 := (reparamDualEval_good (dconst_good (h:=0) q_b) (dconst_good (h:=0) q_ka) (dconst_good (h:=0) q_kx) (dconst_good (h:=0) q_ky) (dconst_good (h:=0) q_kz) (dconst_good (h:=0) q_kp) (dconst_good (h:=0) centerK_inside) g0).1
  change Inside (reverseEval0 C).v _ at u0
  have u1 := dstep_enclose (reparamDualEval_good (dconst_good (h:=(kp-m_kp)) q_b) (dconst_good (h:=(kp-m_kp)) q_ka) (dconst_good (h:=(kp-m_kp)) q_kx) (dconst_good (h:=(kp-m_kp)) q_ky) (dconst_good (h:=(kp-m_kp)) q_kz) (dvar_good p_kp h_kp rfl) (dconst_good (h:=(kp-m_kp)) centerK_inside) g1) (sub_sound h_kp q_kp)
  change Inside (mul (sub C.kp (centerMid C.kp)) (reverseEval1 C).d) _ at u1
  have u2 := dstep_enclose (reparamDualEval_good (dconst_good (h:=(kz-m_kz)) q_b) (dconst_good (h:=(kz-m_kz)) q_ka) (dconst_good (h:=(kz-m_kz)) q_kx) (dconst_good (h:=(kz-m_kz)) q_ky) (dvar_good p_kz h_kz rfl) (dconst_good (h:=(kz-m_kz)) h_kp) (dconst_good (h:=(kz-m_kz)) centerK_inside) g2) (sub_sound h_kz q_kz)
  change Inside (mul (sub C.kz (centerMid C.kz)) (reverseEval2 C).d) _ at u2
  have u3 := dstep_enclose (reparamDualEval_good (dconst_good (h:=(ky-m_ky)) q_b) (dconst_good (h:=(ky-m_ky)) q_ka) (dconst_good (h:=(ky-m_ky)) q_kx) (dvar_good p_ky h_ky rfl) (dconst_good (h:=(ky-m_ky)) h_kz) (dconst_good (h:=(ky-m_ky)) h_kp) (dconst_good (h:=(ky-m_ky)) centerK_inside) g3) (sub_sound h_ky q_ky)
  change Inside (mul (sub C.ky (centerMid C.ky)) (reverseEval3 C).d) _ at u3
  have u4 := dstep_enclose (reparamDualEval_good (dconst_good (h:=(kx-m_kx)) q_b) (dconst_good (h:=(kx-m_kx)) q_ka) (dvar_good p_kx h_kx rfl) (dconst_good (h:=(kx-m_kx)) h_ky) (dconst_good (h:=(kx-m_kx)) h_kz) (dconst_good (h:=(kx-m_kx)) h_kp) (dconst_good (h:=(kx-m_kx)) centerK_inside) g4) (sub_sound h_kx q_kx)
  change Inside (mul (sub C.kx (centerMid C.kx)) (reverseEval4 C).d) _ at u4
  have u5 := dstep_enclose (reparamDualEval_good (dconst_good (h:=(ka-m_ka)) q_b) (dvar_good p_ka h_ka rfl) (dconst_good (h:=(ka-m_ka)) h_kx) (dconst_good (h:=(ka-m_ka)) h_ky) (dconst_good (h:=(ka-m_ka)) h_kz) (dconst_good (h:=(ka-m_ka)) h_kp) (dconst_good (h:=(ka-m_ka)) centerK_inside) g5) (sub_sound h_ka q_ka)
  change Inside (mul (sub C.ka (centerMid C.ka)) (reverseEval5 C).d) _ at u5
  have u6 := dstep_enclose (reparamDualEval_good (dvar_good p_b h_b rfl) (dconst_good (h:=(b-m_b)) h_ka) (dconst_good (h:=(b-m_b)) h_kx) (dconst_good (h:=(b-m_b)) h_ky) (dconst_good (h:=(b-m_b)) h_kz) (dconst_good (h:=(b-m_b)) h_kp) (dconst_good (h:=(b-m_b)) centerK_inside) g6) (sub_sound h_b q_b)
  change Inside (mul (sub C.b (centerMid C.b)) (reverseEval6 C).d) _ at u6
  have U := add_sound (add_sound (add_sound (add_sound (add_sound (add_sound u0 u1) u2) u3) u4) u5) u6
  have H := U.2.trans (val_mon hmargin)
  change _ ≤ val 0 at H
  have z : val 0 = 0 := by simp [val]
  rw [z] at H
  linarith only [H]

#print axioms reverseCheck_sound
theorem reverseCheck_guards {C : SixBox} {b ka kx ky kz kp : ℝ}
    (h_b : Inside C.b b)
    (h_ka : Inside C.ka ka)
    (h_kx : Inside C.kx kx)
    (h_ky : Inside C.ky ky)
    (h_kz : Inside C.kz kz)
    (h_kp : Inside C.kp kp)
    (ok : reverseCheck C = true) : reparamRealGuards b ka kx ky kz kp (1769950275/10000000000:ℝ) := by
  simp only [reverseCheck,reverseGuard,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨g0,g1⟩,g2⟩,g3⟩,g4⟩,g5⟩,g6⟩,hmargin⟩
  exact reparamDualGuards_good (dvar_good h_b h_b (sub_self b)) (dconst_good (h:=0) h_ka) (dconst_good (h:=0) h_kx) (dconst_good (h:=0) h_ky) (dconst_good (h:=0) h_kz) (dconst_good (h:=0) h_kp) (dconst_good (h:=0) centerK_inside) g6

#print axioms reverseCheck_guards
end SharpIntervals
