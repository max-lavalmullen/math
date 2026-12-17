import MathProofs.OrderValueRareFiniteLocalOptimal
import MathProofs.OrderValueRareFiniteLocalize
import MathProofs.OrderValueRareShiftStages

namespace OrderValue
open Set
noncomputable section

def shiftInterval : Set ℝ := Icc (1/4) (13/50)
def shiftCurve (p e : ℝ) : ℝ := shiftHidden p e/shiftRevealed p e

lemma optQ_mem_shiftInterval : optQ∈shiftInterval :=
  ⟨by linarith only [optQ_narrow.1],by linarith only [optQ_narrow.2]⟩

lemma shift_curve_parts_pos {p e : ℝ} (mp : p∈shiftInterval) (e0 : 0≤e) (e1 : e≤1/100) :
    0<shiftHidden p e ∧ 0<shiftRevealed p e := by
  obtain ⟨pl,pu⟩ := mp
  obtain ⟨dp,ae,a1,_,_⟩ := shifted_balance_admissible pl pu e0 e1
  have p0 : 0≤p := by linarith only [pl]
  have ph : p≤1 := by linarith only [pu]
  have a0 : 0≤shiftMean p e := by linarith only [ae,e0]
  have B := finite_peak_base_pos a0 p0 ph e0 e1
  obtain ⟨H,R⟩ := shifted_balance_values dp.ne'
  have D : 0≤finitePeakRight (shiftMean p e) p :=
    mul_nonneg (sub_nonneg.mpr ph) (sub_nonneg.mpr a1)
  constructor <;> linarith only [B,H,R,D]

lemma shift_curve_continuousOn {e : ℝ} (e0 : 0≤e) (e1 : e≤1/100) :
    ContinuousOn (fun p => shiftCurve p e) shiftInterval := by
  have K p (hp : p∈shiftInterval) : 25-11*p-2*p^2≠0 := by
    have h := (shifted_balance_coefficient_bounds hp.1 hp.2 e0 e1).1
    exact ne_of_gt (by linarith only [h])
  have L p (hp : p∈shiftInterval) : shiftPolyL p e≠0 := by
    have h := (shifted_balance_coefficient_bounds hp.1 hp.2 e0 e1).2.1
    exact ne_of_gt (by linarith only [h])
  have E p (hp : p∈shiftInterval) :
      shiftCurve p e=(24-11*p-p^2)/(25-11*p-2*p^2)+
        e*((1-p)*shiftPolyU p e/((25-11*p-2*p^2)*shiftPolyL p e)) := by
    have h := (shifted_balance_admissible hp.1 hp.2 e0 e1).1
    have eq := shifted_balance_ratio_identity p e h.ne' (L p hp) (K p hp)
    unfold shiftCurve
    linarith only [eq]
  have A : ContinuousOn (fun p : ℝ=>(24-11*p-p^2)/(25-11*p-2*p^2)) shiftInterval := by
    apply ContinuousOn.div <;> first | exact K | fun_prop
  have B : ContinuousOn (fun p : ℝ=>(1-p)*shiftPolyU p e/((25-11*p-2*p^2)*shiftPolyL p e)) shiftInterval := by
    apply ContinuousOn.div
    · unfold shiftPolyU; fun_prop
    · unfold shiftPolyL; fun_prop
    · intro p hp; exact mul_ne_zero (K p hp) (L p hp)
  exact (A.add (continuousOn_const.mul B)).congr E

lemma shift_curve_optQ_upper {e : ℝ} (e0 : 0≤e) (e1 : e≤1/100) :
    shiftCurve optQ e≤optRetain+e/40 := by
  let q := optQ
  obtain ⟨ql,qu⟩ := optQ_mem_shiftInterval
  have dp := (shifted_balance_admissible ql qu e0 e1).1
  obtain ⟨K,L,P⟩ := shifted_balance_coefficient_bounds ql qu e0 e1
  have Knz : 25-11*q-2*q^2≠0 := ne_of_gt (by linarith only [K])
  have Ln : shiftPolyL q e≠0 := ne_of_gt (by linarith only [L])
  have eq := shifted_balance_ratio_identity q e dp.ne' Ln Knz
  have qeq : (24-11*q-q^2)/(25-11*q-2*q^2)=optRetain := by
    apply (div_eq_iff Knz).mpr
    have W := opt_retention_square q
    change (24-11*q-q^2)-optRetain*(25-11*q-2*q^2)=(2*optRetain-1)*(q-optQ)^2 at W
    rw [show q-optQ=0 by exact sub_self _] at W
    linarith only [W]
  rw [qeq] at eq
  change shiftHidden q e/shiftRevealed q e≤optRetain+e/40
  linarith only [eq,mul_le_mul_of_nonneg_left P e0]

lemma shift_curve_attained {q e : ℝ} (mq : q∈shiftInterval) (e0 : 0<e) (e1 : e≤1/100) :
    ∃ (a : ℝ) (a0 : 0≤a), a≤1 ∧
      ∃ (Y : Law 2), mu Y≤1 ∧
        let X := rare a e a0 e0 (by linarith only [e1])
        0<rF (stop X) (stop Y) (fun t=>max 1 t) ∧
        hF (stop X) (stop Y) (fun t=>max 1 t) /
          rF (stop X) (stop Y) (fun t=>max 1 t) = shiftCurve q e := by
  obtain ⟨ql,qu⟩ := mq
  obtain ⟨dp,hs,a1,b0,b1⟩ := shifted_balance_admissible ql qu e0.le e1
  obtain ⟨bal,bm⟩ := shifted_balance_plane q e dp.ne'
  let a := shiftMean q e
  let b := shiftShoulderMean q e
  let c := shiftShoulderHigh q e
  have ad : 0≤a := by change 2*e≤a at hs; linarith only [hs,e0]
  have q0 : 0≤q := by linarith only [ql]
  have qc : q≤1 := by linarith only [qu]
  have ec : e≤1 := by linarith only [e1]
  have cd : 0≤c := by
    change 1+(a-e)/2≥0
    linarith only [hs,e0]
  let X := rare a e ad e0 ec
  let Y := two q a c q0 qc ad cd
  have YM : mu Y=b := ((two_calc q a c 0 q0 qc ad cd).1).trans bm
  refine ⟨a,ad,a1,Y,by rw [YM]; exact b1,?_⟩
  obtain ⟨H,R⟩ := shifted_stop_formula ad a1 q0 qc e0 ec hs b0 b1 bm bal
  change hF (stop X) (stop Y) (fun t=>max 1 t)=shiftHidden q e at H
  change rF (stop X) (stop Y) (fun t=>max 1 t)=shiftRevealed q e at R
  change 0<rF (stop X) (stop Y) (fun t=>max 1 t) ∧
    hF (stop X) (stop Y) (fun t=>max 1 t)/rF (stop X) (stop Y) (fun t=>max 1 t)=shiftCurve q e
  rw [H,R]
  exact ⟨(shift_curve_parts_pos ⟨ql,qu⟩ e0.le e1).2,rfl⟩

#print axioms shift_curve_continuousOn
#print axioms shift_curve_optQ_upper
#print axioms shift_curve_attained
end
end OrderValue
