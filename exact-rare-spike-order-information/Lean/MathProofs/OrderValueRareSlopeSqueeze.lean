import MathProofs.OrderValueRareShiftIdentity

namespace OrderValue
noncomputable section

/-- A quadratic base minimum and a continuous perturbation coefficient
determine the first-order coefficient of the perturbed minimum. -/
theorem quadratic_minimum_slope_squeeze
    (I : Set ℝ) (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    {pstar ρ k κ M emax : ℝ}
    (star : pstar∈I) (hk : 0<κ) (em : 0<emax) (M0 : 0≤M)
    (base : f pstar=ρ) (gap : ∀ p∈I, ρ+κ*(p-pstar)^2≤f p)
    (gn : ∀ p∈I, ∀ e, 0<e → e≤emax → 0≤g p e)
    (gu : ∀ e, 0<e → e≤emax → g pstar e≤M)
    (cont : ∀ η>0, ∃ r>0, ∀ p∈I, ∀ e, 0<e → e≤r →
      |p-pstar|≤r → |g p e-k|≤η) :
    ∀ η>0, ∃ δ>0, ∀ e, 0<e → e≤δ → ∀ p∈I,
      (f p+e*g p e≤f pstar+e*g pstar e) →
      |(f p+e*g p e-ρ)/e-k|≤η := by
  intro η nη
  obtain ⟨r,r0,C⟩ := cont η nη
  let δ := min emax (min r (κ*r^2/(M+1)))
  have Mp : 0<M+1 := by linarith only [M0]
  refine ⟨δ,lt_min em (lt_min r0 (div_pos (mul_pos hk (sq_pos_of_pos r0)) Mp)),?_⟩
  intro e e0 ed p pi best
  have ea : e≤emax := ed.trans (min_le_left _ _)
  have rr : e≤r := ed.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ef : e≤κ*r^2/(M+1) := ed.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ef' : e*(M+1)≤κ*r^2 := (le_div_iff₀ Mp).mp ef
  have g0 := mul_nonneg e0.le (gn p pi e e0 ea)
  have gst := mul_le_mul_of_nonneg_left (gu e e0 ea) e0.le
  have dd := gap p pi
  have Q : κ*(p-pstar)^2≤κ*r^2 := by
    rw [base] at best
    nlinarith only [g0,gst,dd,best,ef',e0]
  have pclose : |p-pstar|≤r := by
    by_contra! bad
    have X := mul_pos (sub_pos.mpr bad) (show 0 < |p-pstar|+r by linarith only [abs_nonneg (p-pstar),r0])
    have xx : r^2<(p-pstar)^2 := by
      have R : |p-pstar|^2=(p-pstar)^2 := sq_abs _
      nlinarith only [X,R]
    exact (not_lt_of_ge Q) (mul_lt_mul_of_pos_left xx hk)
  have cs := abs_le.mp (C p pi e e0 rr pclose)
  have ct := abs_le.mp (C pstar star e e0 rr (by simpa only [sub_self,abs_zero] using r0.le))
  have gap0 := mul_nonneg hk.le (sq_nonneg (p-pstar))
  have cl : k-η≤g p e := by linarith only [cs.1]
  have cu : g pstar e≤k+η := by linarith only [ct.2]
  have lo := mul_le_mul_of_nonneg_left cl e0.le
  have hi := mul_le_mul_of_nonneg_left cu e0.le
  apply abs_le.mpr
  constructor
  · have L : k-η≤(f p+e*g p e-ρ)/e := (le_div_iff₀ e0).mpr (by
      nlinarith only [dd,gap0,lo])
    linarith only [L]
  · have U : (f p+e*g p e-ρ)/e≤k+η := (div_le_iff₀ e0).mpr (by
      rw [base] at best
      nlinarith only [best,hi])
    linarith only [U]

#print axioms quadratic_minimum_slope_squeeze
end
end OrderValue
