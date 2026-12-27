import MathProofs.CorrelationGapBlockMinimumGrid
namespace MathProofs.CorrelationGapBlockMinimumGrid
noncomputable section
set_option maxHeartbeats 0

/-- Under the same conditions as the grid reduction, every zero is on the
balanced boundary or range-one diagonal, not merely some minimizer. -/
theorem grid_zero_shape (L:ℕ)(a b c d:ℝ)
    (hc:c≤ 0)(hd:0 < d)(ht:0 < d-2*c)
    (endpos:0<(L:ℝ)^2-b-2*d*L)
    (nn:∀x y z:ℕ,x≤ y→y≤ z→z≤ L→0≤ residual a b c d x y z)
    (x y z:ℕ)(xy:x≤ y)(yz:y≤ z)(zL:z≤ L)
    (zero:residual a b c d x y z=0):
    (x=0∧y=z)∨z≤ x+1:=by
  induction x using Nat.strong_induction_on generalizing y z with
  | h x ih =>
    by_cases X:x=0
    · subst x
      by_cases Y:y=z
      · exact Or.inl ⟨rfl,Y⟩
      · exfalso
        by_cases Z:z=y+1
        · subst z
          have H1:=nn 0 y y (by omega) (by omega) (by omega)
          have H2:=nn 0 (y+1) (y+1) (by omega) (by omega) (by omega)
          have E:=boundary_average a b c d y
          push_cast at H2 zero
          norm_num at H1 H2 zero
          linarith only [H1,H2,E,zero,hd]
        · have H1:=nn 0 (y+1) (z-1) (by omega) (by omega) (by omega)
          rw [Nat.cast_add,Nat.cast_sub (by omega:1≤ z)] at H1
          have E:=balance02 a b c d y 0 z
          rw [swap01 a b c d y 0 z,swap01 a b c d (y+1) 0 (z-1)] at E
          have G:(y:ℝ)+1 < z:=by exact_mod_cast (show y+1 < z by omega)
          have P:=mul_pos ht (by linarith:0<(z:ℝ)-y-1)
          norm_num at H1 E zero
          linarith only [H1,E,zero,P]
    · by_cases S:z≤ x+1
      · exact Or.inr S
      · exfalso
        have gap:0<(z:ℝ)-x-1:=by
          have G:(x:ℝ)+1 < z:=by exact_mod_cast (show x+1 < z by omega)
          linarith
        by_cases Y:(y:ℝ) < d-2*c
        · have E:=balance02 a b c d x y z
          have P:=mul_pos (sub_pos.mpr Y) gap
          by_cases A:x=y
          · subst y
            have H:=nn x (x+1) (z-1) (by omega) (by omega) (by omega)
            rw [Nat.cast_add,Nat.cast_sub (by omega:1≤ z)] at H
            rw [swap01 a b c d (x+1) x (z-1)] at E
            norm_num at H E
            linarith only [H,E,P,zero]
          · by_cases B:y=z
            · subst z
              have H:=nn (x+1) (y-1) y (by omega) (by omega) (by omega)
              rw [Nat.cast_add,Nat.cast_sub (by omega:1≤ y)] at H
              rw [swap12 a b c d (x+1) y (y-1)] at E
              norm_num at H E
              linarith only [H,E,P,zero]
            · have H:=nn (x+1) y (z-1) (by omega) (by omega) (by omega)
              rw [Nat.cast_add,Nat.cast_sub (by omega:1≤ z)] at H
              norm_num at H E
              linarith only [H,E,P,zero]
        · have T:d-2*c≤ y:=le_of_not_gt Y
          by_cases K:z < L
          · have E:=unbalance02 a b c d x y z
            have P:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr T) (by linarith:0≤(z:ℝ)-x+1)
            have H:=nn (x-1) y (z+1) (by omega) (by omega) (by omega)
            have V:residual a b c d (↑(x-1):ℝ) y (↑(z+1):ℝ)=0:=by
              rw [Nat.cast_sub (by omega:1≤ x),Nat.cast_add] at H ⊢
              norm_num at H ⊢
              linarith only [H,E,P,zero]
            have A:=ih (x-1) (by omega) y (z+1) (by omega) (by omega) (by omega) V
            omega
          · have K':z=L:=by omega
            subst z
            by_cases J:y < L
            · have E:=unbalance02 a b c d x L y
              have YL:(y:ℝ) < L:=by exact_mod_cast J
              have XY:(x:ℝ)≤ y:=by exact_mod_cast xy
              have P:=mul_neg_of_neg_of_pos (by linarith: d-2*c-(L:ℝ) < 0) (by linarith:0<(y:ℝ)-x+1)
              rw [swap12 a b c d (x-1) L (y+1),swap12 a b c d x L y] at E
              have H:=nn (x-1) (y+1) L (by omega) (by omega) (by omega)
              rw [Nat.cast_sub (by omega:1≤ x),Nat.cast_add] at H
              norm_num at H
              linarith only [H,E,P,zero]
            · have J':y=L:=by omega
              subst y
              have H:=nn 0 L L (by omega) (by omega) (by omega)
              norm_num at H
              have E:residual a b c d x L L-residual a b c d 0 L L=
                  (x:ℝ)*((L:ℝ)^2-b-2*d*L-c*x):=by unfold residual;ring
              have Xpos:0<(x:ℝ):=by exact_mod_cast (show 0 < x by omega)
              have P:=mul_pos Xpos (by nlinarith [mul_nonpos_of_nonpos_of_nonneg (show c≤ 0 from hc) Xpos.le] : 0<(L:ℝ)^2-b-2*d*L-c*x)
              linarith only [H,E,P,zero]

#print axioms grid_zero_shape
end
end MathProofs.CorrelationGapBlockMinimumGrid
