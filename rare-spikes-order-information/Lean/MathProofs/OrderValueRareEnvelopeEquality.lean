import MathProofs.OrderValueRareBalanceSlack
namespace OrderValue
noncomputable section

theorem rare_envelope_equality {a p D u : ℝ} (p0 : 0≤p) (p1 : p≤1) (u0 : 0≤u)
    (first : D≤a*(1+p)/2-u/2) (second : D≤(1-p)*(1-a))
    (eqH : 2*(1-optRetain)*peakBase a p≤optRetain*D) :
      p=optQ ∧ a=balancedMean p ∧ u=0 := by
  let A := balancedMean p
  let r := optRetain
  let k := 2*(1-r)
  let M := (1+p)/2
  let N := 1-p
  let C := (6+p)/4
  have rl : 19/20≤r := optRetain_ge_nineteen_twentieths
  have ru : r≤1 := opt_retention_bounds.2
  have r0 : 0<r := by linarith only [rl]
  have k0 : 0≤k := by dsimp [k]; linarith only [ru]
  have k1 : k≤1/10 := by dsimp [k]; linarith only [rl]
  have M0 : 1/2≤M := by dsimp [M]; linarith only [p0]
  have N0 : 0≤N := sub_nonneg.mpr p1
  have C0 : 0≤C := by dsimp [C]; linarith only [p0]
  have C1 : C≤7/4 := by dsimp [C]; linarith only [p1]
  have v1 : 0<r*M-k*C := by
    have a := mul_le_mul_of_nonneg_left M0 r0.le
    have b := mul_le_mul_of_nonneg_left C1 k0
    linarith only [a,b,rl,k1]
  have v2 : 0≤r*N+k*C := add_nonneg (mul_nonneg r0.le N0) (mul_nonneg k0 C0)
  have den : 0<3-p := by linarith only [p1]
  have eq0 : (3-p)*A=2*(1-p) := by
    unfold A balancedMean
    field_simp [den.ne']
  have E1 : (k*peakBase A p-r*(A*M))*(3-p) =
      (2*r-1)*(p-optQ)^2 := by
    calc
      _ = ratN p-r*ratD p := by
        have Z := congrArg (fun t : ℝ => t*(k/4*(6+p)-r*(1+p)/2)) eq0
        dsimp only [peakBase,M,k,ratN,ratD] at *
        nlinarith only [Z]
      _ = _ := opt_retention_square p
  have center : r*(A*M)≤k*peakBase A p := by
    have nn := mul_nonneg (show 0≤2*r-1 by linarith only [rl]) (sq_nonneg (p-optQ))
    exact le_of_mul_le_mul_right (by linarith only [E1,nn]) den
  have equal : A*M=N*(1-A) := by
    obtain ⟨_,_,bal⟩ := balancedMean_extended p p0 p1
    change (1-p)*A+p*(1+A/2)=1-A/2 at bal
    dsimp [M,N]
    linarith only [bal]
  have E : peakBase a p=peakBase A p+C*(a-A) := by dsimp [peakBase,C]; ring
  have left : k*peakBase A p-r*(A*M)+r*u/2≤(r*M-k*C)*(a-A) := by
    have H : D≤a*M-u/2 := by dsimp [M]; linarith only [first]
    have hh := mul_le_mul_of_nonneg_left H r0.le
    rw [E] at eqH
    nlinarith only [hh,eqH]
  have right : k*peakBase A p-r*(A*M)≤-(r*N+k*C)*(a-A) := by
    have hh := mul_le_mul_of_nonneg_left second r0.le
    have hh' : r*D≤r*(N*(1-a)) := hh
    rw [E] at eqH
    rw [equal]
    nlinarith only [hh',eqH]
  have cenEq : k*peakBase A p-r*(A*M)=0 := by
    rcases le_total a A with L | L
    · have mm := mul_nonpos_of_nonneg_of_nonpos v1.le (sub_nonpos.mpr L)
      linarith only [center,left,mm,mul_nonneg r0.le u0]
    · have mm := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr v2) (sub_nonneg.mpr L)
      linarith only [center,right,mm]
  have pe : p=optQ := by
    rw [cenEq,zero_mul] at E1
    by_contra h
    have nn := mul_pos (show 0<2*r-1 by linarith only [rl]) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
    linarith only [E1,nn]
  have pLt : p<1 := by rw [pe]; linarith only [optQ_range.2]
  have v2' : 0<r*N+k*C :=
    add_pos_of_pos_of_nonneg (mul_pos r0 (sub_pos.mpr pLt)) (mul_nonneg k0 C0)
  have aL : A≤a := by
    by_contra z
    have bad := mul_neg_of_pos_of_neg v1 (sub_neg.mpr (lt_of_not_ge z))
    linarith only [left,cenEq,bad,mul_nonneg r0.le u0]
  have aR : a≤A := by
    by_contra z
    have bad := mul_neg_of_neg_of_pos (neg_lt_zero.mpr v2') (sub_pos.mpr (lt_of_not_ge z))
    linarith only [right,cenEq,bad]
  have ae : a=A := le_antisymm aR aL
  refine ⟨pe,ae,le_antisymm ?_ u0⟩
  rw [ae,sub_self,mul_zero,cenEq,zero_add] at left
  exact nonpos_of_mul_nonpos_right (by linarith only [left] : r*u≤0) r0

#print axioms rare_envelope_equality
end
end OrderValue
