import MathProofs.OrderValueManySureSecondOrder.ManySureMonotoneStrict
namespace ManySure
open Finset
noncomputable section

theorem one_loss_lower : (62/1000:ℝ)<lossSup 1 := by
  apply lt_of_lt_of_le _ (bp_best_le_sup 1 0 1 (by omega) (by omega))
  apply lt_of_lt_of_le _ ((bpQ 1 0 1).best_dominates (bpQ_valid 1 0 1 (by omega) (by omega)) (3/4) (by norm_num) (by norm_num))
  norm_num [bpQ,Quad.val,Quad.qd,Quad.qn,T,α,E]

theorem two_diag_bound (r : ℕ) (hr : r<2) : (diagQ 2 r).best≤(93/1000:ℝ) := by
  let y:=(diagQ 2 r).arg
  have H:=(diagQ 2 r).arg_properties (diagQ_valid 2 r hr)
  change 0≤y ∧ _ at H
  change (diagQ 2 r).val y≤_
  unfold Quad.val
  apply (div_le_iff₀ ((diagQ 2 r).dpos (diagQ_valid 2 r hr) y H.1)).2
  interval_cases r
  · norm_num [diagQ,Quad.qn,Quad.qd,T,α,E]
    nlinarith [sq_nonneg (y-1535/4186)]
  · norm_num [diagQ,Quad.qn,Quad.qd,T,α,E]
    nlinarith [sq_nonneg (y-87/236)]

theorem two_bp_bound (r l : ℕ) (hr : r<2) (hl:l≤r+1) : (bpQ 2 r l).best≤(93/1000:ℝ) := by
  let y:=(bpQ 2 r l).arg
  have H:=(bpQ 2 r l).arg_properties (bpQ_valid 2 r l hr hl)
  change 0≤y ∧ _ at H
  change (bpQ 2 r l).val y≤_
  unfold Quad.val
  apply (div_le_iff₀ ((bpQ 2 r l).dpos (bpQ_valid 2 r l hr hl) y H.1)).2
  interval_cases r <;> interval_cases l
  · norm_num [bpQ,Quad.qn,Quad.qd,T,α,E];linarith [H.1]
  · norm_num [bpQ,Quad.qn,Quad.qd,T,α,E];nlinarith [sq_nonneg (y-351/482)]
  · norm_num [bpQ,Quad.qn,Quad.qd,T,α,E];linarith [H.1]
  · norm_num [bpQ,Quad.qn,Quad.qd,T,α,E];nlinarith [sq_nonneg (y-973/1341)]
  · norm_num [bpQ,Quad.qn,Quad.qd,T,α,E];nlinarith [sq_nonneg (y-1057/1788)]

theorem two_loss_upper : lossSup 2≤(93/1000:ℝ) := by
  classical
  rw [exactScaled_eq 2 (by omega)]
  unfold exactScaled
  rw [dif_pos (by omega)]
  apply max'_le
  intro v hv
  unfold candidates at hv
  obtain ⟨r,hr,hv⟩:=mem_biUnion.mp hv
  have R:=mem_range.mp hr
  rcases mem_insert.mp hv with h|h
  · rw [h];exact two_diag_bound r R
  · obtain ⟨l,hl,rfl⟩:=mem_image.mp h
    exact two_bp_bound r l R (by have :=mem_range.mp hl;omega)

theorem exact_retention_strict (m : ℕ) (hm : 0<m) :
    1-exactScaled m/((m:ℝ)+1)<1-exactScaled (m+1)/((m:ℝ)+2) := by
  by_cases H:2≤m
  · exact exact_retention_strict_from_two m H
  · have he:m=1:=by omega
    subst m
    rw [←exactScaled_eq 1 (by omega),←exactScaled_eq 2 (by omega)]
    norm_num
    linarith [one_loss_lower,two_loss_upper]

#print axioms one_loss_lower
#print axioms two_loss_upper
#print axioms exact_retention_strict
end
end ManySure
