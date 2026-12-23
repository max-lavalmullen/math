import MathProofs.OrderValueRareFiniteGapIdentity
import MathProofs.OrderValueRareFiniteSupport
import MathProofs.OrderValueRareFiniteSaturate
import MathProofs.OrderValueRareShiftUnique

namespace OrderValue
noncomputable section

theorem rare_finite_local_equality {n : ℕ} (Y : Law n) {a e : ℝ}
    (a0 : 0≤a) (a1 : a≤1) (e0 : 0<e) (e1 : e≤1/100)
    (hs : 2*e≤a) (b1 : mu Y≤1) (w1 : stop Y a≤1)
    (xb : 1≤a+(1-e)*mu Y)
    (mp : finiteSpikeTentWeight Y a e∈shiftInterval) :
    let X := rare a e a0 e0 (by linarith only [e1])
    let H := hF (stop X) (stop Y) (fun t=>max 1 t)
    let R := rF (stop X) (stop Y) (fun t=>max 1 t)
    let p := finiteSpikeTentWeight Y a e
    0<R → H/R=shiftCurve p e →
      a=shiftMean p e ∧
      (∀ i, 0<Y.p i → Y.x i=a ∨ Y.x i=1+(a-e)/2) ∧
      (∑ i, if Y.x i=1+(a-e)/2 then Y.p i else 0)=p := by
  let ec : e≤1 := by linarith only [e1]
  let X := rare a e a0 e0 ec
  let Z := fun t : ℝ=>max 1 t
  let H := hF (stop X) (stop Y) Z
  let R := rF (stop X) (stop Y) Z
  let p := finiteSpikeTentWeight Y a e
  change 0<R → H/R=shiftCurve p e → _
  intro R0 eq
  obtain ⟨HH,DL,DR⟩ := rare_actual_finite_envelope Y a0 a1 e0 ec hs b1 w1 xb
  obtain ⟨am,_,leq,req⟩ := finite_peak_saturates mp.1 mp.2 e0.le e1 a0 R0 HH DL DR eq
  have al : a<1 := am ▸ shift_mean_lt_one mp.1 mp.2 e0.le e1
  have ae : 0<a-e := by linarith only [hs,e0]
  have ae1 : a-e≤1 := by linarith only [a1,e0]
  obtain ⟨_,_,_,df,dq,_,_⟩ := tail_summary Y (a-e) ae.le ae1
  obtain ⟨_,_,_,_,_,_,wf⟩ := tail_summary Y a a0 a1
  have dp : tailTent Y (a-e)=p*(a-e)/2 := by
    have T : p*(a-e)=2*tailTent Y (a-e) := div_mul_cancel₀ _ ae.ne'
    linarith only [T]
  have pq : p≤tailWeight Y := (div_le_iff₀ ae).mpr (by linarith only [dq])
  have DD := rare_actual_finite_gap_identity Y a0 a1 e0 ec hs b1 w1 xb
  obtain ⟨B,W,P,F⟩ := finite_peak_moments_eq al (by linarith only [e1])
    pq df dp (stop_ge_mu Y a) wf DD leq req
  exact ⟨am,finite_shoulder_support Y al ae P F dp W B⟩

#print axioms rare_finite_local_equality
end
end OrderValue
