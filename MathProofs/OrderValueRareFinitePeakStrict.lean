import MathProofs.OrderValueRareFinitePeakMax

namespace OrderValue
noncomputable section

/-- The finite scalar envelope peaks at the shifted midpoint-balance point. -/
theorem finite_peak_strict {a p e : ℝ}
    (ne : a≠shiftMean p e) (a0 : 0≤a) (p0 : 1/4≤p) (p1 : p≤13/50)
    (e0 : 0≤e) (e1 : e≤1/100) :
    min (finitePeakLeft a p e) (finitePeakRight a p)/finitePeakBase a p e <
      finitePeakRight (shiftMean p e) p/finitePeakBase (shiftMean p e) p e := by
  let m := 3/2+(1-e)*p/4
  let v := 3-3*e/2-e*(1-e)*p/4
  let l := (p+1-e*(1-p/2))/2
  let u := -p*e/2-e*p*(1-e/2)/2
  let A := shiftMean p e
  have pn : 0≤p := by linarith only [p0]
  have ph : p≤1 := by linarith only [p1]
  have en : 0≤1-e := by linarith only [e1]
  have m0 : 0≤m := by
    dsimp [m]
    linarith only [mul_nonneg en pn]
  have vp : 0<v := by
    have M := mul_le_mul_of_nonneg_right ph e0
    have N := mul_le_mul_of_nonneg_left (show 1-e≤1 by linarith only [e0]) (mul_nonneg e0 pn)
    dsimp [v]
    nlinarith only [M,N,e1]
  have l0 : 0<l := by
    have E := mul_le_mul_of_nonneg_left (show 1-p/2≤1 by linarith only [pn]) e0
    dsimp [l]
    linarith only [E,pn,e1]
  have u0 : u≤0 := by
    have E := mul_nonneg (mul_nonneg e0 pn) (show 0≤1-e/2 by linarith only [e1])
    dsimp [u]
    nlinarith only [E,mul_nonneg pn e0]
  obtain ⟨dp,hA,_,_,_⟩ := shifted_balance_admissible p0 p1 e0 e1
  have A0 : 0≤A := by change 2*e≤A at hA; linarith only [hA,e0]
  have d (x : ℝ) (x0 : 0≤x) : 0<m*x+v :=
    add_pos_of_nonneg_of_pos (mul_nonneg m0 x0) vp
  have EA : finitePeakLeft A p e=finitePeakRight A p := finite_peak_intersection p e dp.ne'
  have B (x : ℝ) : finitePeakBase x p e=m*x+v := (finite_peak_linear_forms x p e).1
  have L (x : ℝ) : finitePeakLeft x p e=l*x+u := (finite_peak_linear_forms x p e).2
  change _<finitePeakRight A p/finitePeakBase A p e
  rw [B a,B A]
  rcases lt_or_gt_of_ne ne with q | q
  · rw [←EA,L A]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (d a a0).le) ?_
    rw [L a]
    apply (div_lt_div_iff₀ (d a a0) (d A A0)).mpr
    have k : 0<l*v-u*m := sub_pos.mpr
      (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg u0 m0) (mul_pos l0 vp))
    nlinarith only [mul_pos (sub_pos.mpr q) k]
  · refine lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right _ _) (d a a0).le) ?_
    unfold finitePeakRight
    apply (div_lt_div_iff₀ (d a a0) (d A A0)).mpr
    have h : 0<1-p := by linarith only [p1]
    have X := mul_pos (mul_pos h (sub_pos.mpr q)) (add_pos_of_nonneg_of_pos m0 vp)
    nlinarith only [X]

#print axioms finite_peak_strict
end
end OrderValue
