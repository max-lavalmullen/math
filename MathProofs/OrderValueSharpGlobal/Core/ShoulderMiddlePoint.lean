import MathProofs.OrderValueSharpGlobal.Core.ShoulderEscape
namespace SharpIntervals
open OrderValue
noncomputable section

/-- At the limiting shoulders, the normalized cutoff increment dominates
the normalized tent.  Its slack and the two outside tails control the
distance to the two-point support. -/
theorem shoulder_middle_point {a t : ℝ} (ha : 1/2≤a) (ha' : a≤3/5) :
    let c:=1+a/2
    let D:=(min t 1-min t a)/(1-a)-tent t 1 (1+a)/a
    0≤D ∧ min |t-a| |t-c|≤max 0 (a-t)+max 0 (t-c)+D := by
  dsimp only
  let c:=1+a/2
  have a0 : 0<a := by linarith
  have a1 : a<1 := by linarith
  have c1 : 1≤c := by dsimp [c]; linarith
  have cU : c≤1+a := by dsimp [c]; linarith
  rcases le_total t a with h|h
  · have t1 := h.trans a1.le
    rw [min_eq_left t1,min_eq_left h,sub_self,zero_div,tent_zero_left _ _ _ t1 (by linarith),zero_div,sub_zero]
    refine ⟨le_rfl,?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
    have I := min_le_left (-(t-a)) |t-(1+a/2)|
    linarith only [I,le_max_left 0 (t-(1+a/2))]
  · rcases le_total t 1 with q|q
    · rw [min_eq_left q,min_eq_right h,tent_zero_left _ _ _ q (by linarith),zero_div,sub_zero]
      have d0 : 0≤(t-a)/(1-a) := div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr a1.le)
      refine ⟨d0,?_⟩
      have E : t-a≤(t-a)/(1-a) := by
        apply (le_div_iff₀ (sub_pos.mpr a1)).2
        nlinarith only [mul_nonneg (sub_nonneg.mpr h) a0.le]
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [min_le_left (t-a) |t-(1+a/2)|,E,le_max_left 0 (a-t),le_max_left 0 (t-(1+a/2))]
    · have h1 : a≤t := a1.le.trans q
      rw [min_eq_right q,min_eq_right h1,div_self (sub_ne_zero.mpr a1.ne')]
      rcases le_total t c with q'|q'
      · have U : t≤1+a := q'.trans cU
        have D : tent t 1 (1+a)=2*(t-1) := by
          unfold tent
          rw [max_eq_left q,max_eq_right U,max_eq_right (show t≤(1+(1+a))/2 by dsimp [c] at q'; linarith)]
          ring
        rw [D]
        have Dc : c-t≤1-2*(t-1)/a := by
          have e : 1-2*(t-1)/a = (a-2*(t-1))/a := by field_simp [a0.ne'] <;> ring
          rw [e]
          apply (le_div_iff₀ a0).2
          nlinarith only [mul_nonneg (sub_nonneg.mpr q') (show 0≤2-a by linarith),show c=1+a/2 by rfl]
        have d0 : 0≤1-2*(t-1)/a := (sub_nonneg.mpr q').trans Dc
        refine ⟨d0,?_⟩
        rw [abs_of_nonpos (show t-(1+a/2)≤0 by dsimp [c] at q'; linarith)]
        have B := min_le_right |t-a| (-(t-(1+a/2)))
        dsimp [c] at Dc
        linarith only [B,Dc,le_max_left 0 (a-t),le_max_left 0 (t-(1+a/2))]
      · rcases le_total t (1+a) with U|U
        · have D : tent t 1 (1+a)=2*(1+a-t) := by
            unfold tent
            rw [max_eq_left q,max_eq_right U,max_eq_left (show (1+(1+a))/2≤t by dsimp [c] at q'; linarith)]
            ring
          rw [D]
          have E : 2*(1+a-t)/a≤1 := (div_le_one a0).2 (by dsimp [c] at q'; linarith)
          have d0 : 0≤1-2*(1+a-t)/a := sub_nonneg.mpr E
          refine ⟨d0,?_⟩
          rw [abs_of_nonneg (show 0≤t-(1+a/2) by dsimp [c] at q'; linarith)]
          linarith only [min_le_right |t-a| (t-(1+a/2)),le_max_right 0 (t-(1+a/2)),le_max_left 0 (a-t),d0]
        · have D : tent t 1 (1+a)=0 := by
            unfold tent
            rw [max_eq_left q,max_eq_left U,max_eq_left (show (1+(1+a))/2≤t by linarith)]
            ring
          rw [D,zero_div,sub_zero]
          refine ⟨zero_le_one,?_⟩
          rw [abs_of_nonneg (show 0≤t-(1+a/2) by dsimp [c] at q'; linarith)]
          linarith only [min_le_right |t-a| (t-(1+a/2)),le_max_right 0 (t-(1+a/2)),le_max_left 0 (a-t)]

#print axioms shoulder_middle_point
end
end SharpIntervals
