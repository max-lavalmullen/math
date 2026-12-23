import MathProofs.OrderValueRareFinitePeakStrict
import MathProofs.OrderValueRareFiniteLocalOptimal

namespace OrderValue
noncomputable section

lemma shift_mean_lt_one {p e : ℝ} (pl : 1/4≤p) (pu : p≤13/50)
    (e0 : 0≤e) (e1 : e≤1/100) : shiftMean p e<1 := by
  have dp := (shifted_balance_admissible pl pu e0 e1).1
  have p0 : 0≤p := by linarith only [pl]
  have ph : p≤1 := by linarith only [pu]
  have ep := mul_le_mul e1 ph p0 (by norm_num : (0:ℝ)≤1/100)
  unfold shiftMean
  apply (div_lt_iff₀ dp).mpr
  unfold shiftDiv
  nlinarith only [ep,e1,p0,mul_nonneg (sq_nonneg e) p0]

/-- Equality in the one-dimensional ratio envelope forces the mean
to equal the balance point and all scalar inequalities to saturate. -/
lemma finite_peak_saturates {p e a H R : ℝ}
    (pl : 1/4≤p) (pu : p≤13/50) (e0 : 0≤e) (e1 : e≤1/100)
    (a0 : 0≤a) (R0 : 0<R) (bH : finitePeakBase a p e≤3*H)
    (lD : 6*(R-H)≤finitePeakLeft a p e)
    (rD : 6*(R-H)≤finitePeakRight a p)
    (ratio : H/R=shiftHidden p e/shiftRevealed p e) :
    a=shiftMean p e ∧ 3*H=finitePeakBase a p e ∧
      6*(R-H)=finitePeakLeft a p e ∧ 6*(R-H)=finitePeakRight a p := by
  let A := shiftMean p e
  let M := finitePeakBase a p e
  let MA := finitePeakBase A p e
  let V := finitePeakRight A p
  let D := 6*(R-H)
  have p0 : 0≤p := by linarith only [pl]
  have p1 : p≤1 := by linarith only [pu]
  have M0 : 0<M := finite_peak_base_pos a0 p0 p1 e0 e1
  obtain ⟨dp,Ae,_,_,_⟩ := shifted_balance_admissible pl pu e0 e1
  have A0 : 0≤A := by change 2*e≤A at Ae; linarith only [Ae,e0]
  have MA0 : 0<MA := finite_peak_base_pos A0 p0 p1 e0 e1
  have V0 : 0<V := mul_pos (by linarith only [pu]) (sub_pos.mpr (shift_mean_lt_one pl pu e0 e1))
  obtain ⟨h,r⟩ := shifted_balance_values dp.ne'
  change 3*shiftHidden p e=MA at h
  change 6*(shiftRevealed p e-shiftHidden p e)=V at r
  have rb : 0<shiftRevealed p e := by linarith only [h,r,MA0,V0]
  have eq0 := (div_eq_div_iff R0.ne' rb.ne').mp ratio
  have EQ : D*MA=V*(3*H) := by
    rw [←h,←r]
    change (6*(R-H))*(3*shiftHidden p e)=
      (6*(shiftRevealed p e-shiftHidden p e))*(3*H)
    nlinarith only [eq0]
  have H0 : 0<3*H := M0.trans_le bH
  have D0 : 0≤D := by
    apply (mul_nonneg_iff_of_pos_right MA0).mp
    rw [EQ]
    exact mul_nonneg V0.le H0.le
  have am : a=A := by
    by_contra n
    have st := finite_peak_strict n a0 pl pu e0 e1
    have lhs : D/(3*H)≤min (finitePeakLeft a p e) (finitePeakRight a p)/M :=
      (div_le_div_of_nonneg_left D0 M0 bH).trans
      (div_le_div_of_nonneg_right (le_min lD rD) M0.le)
    have rel : D/(3*H)=V/MA := (div_eq_div_iff H0.ne' MA0.ne').mpr EQ
    exact (not_lt_of_ge (le_of_eq rel.symm)) (lhs.trans_lt st)
  have sameM : M=MA := by dsimp [M,MA]; rw [←am]
  have dv : D≤V := by dsimp [V]; rw [←am]; exact rD
  have EqD : D=V := by
    refine le_antisymm dv ?_
    apply le_of_not_gt
    intro j
    have j' := mul_lt_mul_of_pos_right j MA0
    rw [EQ] at j'
    have k := mul_le_mul_of_nonneg_left bH V0.le
    change V*M≤V*(3*H) at k
    rw [sameM] at k
    linarith only [j',k]
  have eqH : 3*H=M := by
    rw [EqD] at EQ
    exact (mul_left_cancel₀ V0.ne' EQ).symm.trans sameM.symm
  have EqL : D=finitePeakLeft a p e := by
    rw [am,finite_peak_intersection p e dp.ne']
    exact EqD
  exact ⟨am,eqH,EqL,by rw [am]; exact EqD⟩

#print axioms finite_peak_saturates
end
end OrderValue
