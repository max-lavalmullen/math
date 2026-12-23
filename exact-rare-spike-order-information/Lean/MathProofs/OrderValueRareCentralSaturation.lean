import MathProofs.OrderValueRareEnvelopeEquality
import MathProofs.OrderValueRareMarginBox
namespace OrderValue
noncomputable section

/-- Equality in the central affine envelope determines even the shoulder mean and cap values. -/
theorem rare_central_saturation {a p b w f H R : ℝ}
    (p0 : 0≤p) (p1 : p≤1) (bw : b≤w) (df : p*a/2≤f)
    (Hlower : 3+3*a/2+f/2≤3*H)
    (Dexact : 6*(R-H) = (p*a + a+b-w-|a+b+w-2|)/2)
    (Dcap : 6*(R-H)≤(1-p)*(1-a)) (equality : H≤optRetain*R) :
    p=optQ ∧ a=balancedMean optQ ∧ b=1-a/2 ∧ w=b ∧ f=p*a/2 := by
  let u := |a+b+w-2|
  let D := 6*(R-H)
  let r := optRetain
  let k := 2*(1-r)
  have r0 : 0<r := by linarith only [optRetain_ge_nineteen_twentieths]
  have r1 : r<1 := by
    have hh : Real.sqrt (102:ℝ)≤11 := by
      nlinarith only [sqrt102_sq,Real.sqrt_nonneg (102:ℝ)]
    dsimp [r,optRetain]
    linarith only [hh]
  have k0 : 0<k := by dsimp [k]; linarith only [r1]
  have hu : 0≤u := abs_nonneg _
  have d1 : D≤a*(1+p)/2-u/2 := by
    change D=(p*a+a+b-w-u)/2 at Dexact
    nlinarith only [Dexact,bw]
  have hlow : peakBase a p≤3*H := by
    unfold peakBase
    nlinarith only [Hlower,df]
  have chain := mul_le_mul_of_nonneg_left hlow k0.le
  have last : k*(3*H)≤r*D := by
    dsimp only [k,D,r]
    nlinarith only [equality]
  obtain ⟨pe,ae,ue⟩ := rare_envelope_equality p0 p1 hu d1 Dcap (chain.trans last)
  have envelope := peak_base_balance_slack p0 p1 d1 Dcap
  rw [ue,mul_zero,zero_div,add_zero] at envelope
  change r*D≤k*peakBase a p at envelope
  have hle : 3*H≤peakBase a p :=
    le_of_mul_le_mul_left (last.trans envelope) k0
  have fe : f=p*a/2 := by
    unfold peakBase at hle
    nlinarith only [Hlower,hle,df]
  have center : r*(a*(1+p)/2)=k*peakBase a p := by
    rw [ae,pe]
    have z := opt_retention_square optQ
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at z
    have j : (3-optQ)*balancedMean optQ=2*(1-optQ) := by
      unfold balancedMean
      field_simp [show 3-optQ≠0 by linarith only [optQ_range.2]]
    let A := balancedMean optQ
    change (3-optQ)*A=2*(1-optQ) at j
    have zz := congrArg (fun t : ℝ => t*(k*(6+optQ)/4-r*(1+optQ)/2)) j
    apply (mul_right_inj' (show 3-optQ≠0 by linarith only [optQ_range.2])).mp
    change (3-optQ)*(r*(A*(1+optQ)/2))=(3-optQ)*(k*peakBase A optQ)
    change ratN optQ-r*ratD optQ=0 at z
    dsimp only [k,peakBase,ratN,ratD] at *
    nlinarith only [zz,z]
  have de : D=a*(1+p)/2 := by
    apply le_antisymm
    · simpa only [ue,zero_div,sub_zero] using d1
    · refine le_of_mul_le_mul_left ?_ r0
      rw [center]
      exact chain.trans last
  have wb : w=b := by
    change D=(p*a+a+b-w-u)/2 at Dexact
    rw [de,ue] at Dexact
    nlinarith only [Dexact]
  have line : a+b+w-2=0 := abs_eq_zero.mp ue
  exact ⟨pe,ae.trans (congrArg balancedMean pe),by linarith only [line,wb],wb,fe⟩

#print axioms rare_central_saturation
end
end OrderValue
