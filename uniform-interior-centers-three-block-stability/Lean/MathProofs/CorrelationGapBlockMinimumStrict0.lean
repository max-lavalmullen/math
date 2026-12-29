import MathProofs.CorrelationGapBlockMinimumResidue0
namespace MathProofs.CorrelationGapBlockMinimumGrid.R0
noncomputable section
set_option maxHeartbeats 0
theorem diag0_high_above_strict (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0< diag0 (u+2) (u+2-0+1+t):=by
  have E:diag0 (u+2) (u+2-0+1+t)=(18*t^3*u^2 + 69*t^3*u + 63*t^3 + 36*t^2*u^3 + 267*t^2*u^2 + 618*t^2*u + 447*t^2 + 96*t*u^3 + 612*t*u^2 + 1269*t*u + 849*t + 60*u^3 + 363*u^2 + 720*u + 465):=by unfold diag0 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag0_low_pos_strict (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0< diag0 (u+1+t+1+0) (u+1):=by
  have E:diag0 (u+1+t+1+0) (u+1)=(18*t^5 + 72*t^4*u + 138*t^4 + 90*t^3*u^2 + 393*t^3*u + 393*t^3 + 36*t^2*u^3 + 303*t^2*u^2 + 720*t^2*u + 507*t^2 + 48*t*u^3 + 276*t*u^2 + 501*t*u + 285*t + 12*u^3 + 63*u^2 + 102*u + 51):=by unfold diag0 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag0_low_zero_strict (u:ℝ)(hu:0≤ u):0< diag0 (u+2) (0):=by
  have E:diag0 (u+2) (0)=(18*u^5 + 156*u^4 + 534*u^3 + 900*u^2 + 744*u + 240):=by unfold diag0 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag0_strict (m k:ℕ)(hm:2≤ m)(off:k+0≠ m):0< diag0 m k:=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have U:0≤(m:ℝ)-2:=by linarith
  by_cases H:k+0=m
  · exact (off H).elim
  · by_cases H':m< k+0
    · have E:(m:ℝ)+1≤(k:ℝ)+0:=by exact_mod_cast (show m+1≤ k+0 by omega)
      have V:0≤(k:ℝ)-m+0-1:=by linarith
      have T:=diag0_high_above_strict ((m:ℝ)-2) ((k:ℝ)-m+0-1) U V
      convert T using 1 <;> congr 1 <;> linarith
    · by_cases K:k=0
      · subst k;simpa using diag0_low_zero_strict ((m:ℝ)-2) U
      · have K':1≤(k:ℝ):=by exact_mod_cast (show 1≤ k by omega)
        have E:(k:ℝ)+1+0≤ m:=by exact_mod_cast (show k+1+0≤ m by omega)
        have V:0≤(k:ℝ)-1:=by linarith
        have W:0≤(m:ℝ)-k-1-0:=by linarith
        have T:=diag0_low_pos_strict ((k:ℝ)-1) ((m:ℝ)-k-1-0) V W
        convert T using 1 <;> congr 1 <;> linarith
theorem diag0_zero_only (m k:ℕ)(hm:2≤ m)(h:diag0 m k=0):k+0=m:=by
  by_contra H
  have P:=diag0_strict m k hm H
  linarith
theorem diag1_high_exact_strict (u:ℝ)(hu:0≤ u):0< diag1 (u+2) (u+2-0):=by
  have E:diag1 (u+2) (u+2-0)=(16*u^3 + 88*u^2 + 160*u + 96):=by unfold diag1 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag1_high_above_strict (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0< diag1 (u+2) (u+2-0+1+t):=by
  have E:diag1 (u+2) (u+2-0+1+t)=(18*t^3*u^2 + 69*t^3*u + 63*t^3 + 36*t^2*u^3 + 285*t^2*u^2 + 687*t^2*u + 510*t^2 + 120*t*u^3 + 790*t*u^2 + 1681*t*u + 1147*t + 100*u^3 + 611*u^2 + 1223*u + 796):=by unfold diag1 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag1_low_pos_strict (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0< diag1 (u+1+t+1+0) (u+1):=by
  have E:diag1 (u+1+t+1+0) (u+1)=(18*t^5 + 72*t^4*u + 132*t^4 + 90*t^3*u^2 + 357*t^3*u + 348*t^3 + 36*t^2*u^3 + 249*t^2*u^2 + 553*t^2*u + 398*t^2 + 24*t*u^3 + 146*t*u^2 + 293*t*u + 194*t + 4*u^3 + 27*u^2 + 57*u + 38):=by unfold diag1 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag1_low_zero_strict (u:ℝ)(hu:0≤ u):0< diag1 (u+2) (0):=by
  have E:diag1 (u+2) (0)=(18*u^5 + 150*u^4 + 501*u^3 + 841*u^2 + 712*u + 244):=by unfold diag1 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag1_strict (m k:ℕ)(hm:2≤ m):0< diag1 m k:=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have U:0≤(m:ℝ)-2:=by linarith
  by_cases H:k+0=m
  · have E:(k:ℝ)+0=m:=by exact_mod_cast H
    have T:=diag1_high_exact_strict ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith
  · by_cases H':m< k+0
    · have E:(m:ℝ)+1≤(k:ℝ)+0:=by exact_mod_cast (show m+1≤ k+0 by omega)
      have V:0≤(k:ℝ)-m+0-1:=by linarith
      have T:=diag1_high_above_strict ((m:ℝ)-2) ((k:ℝ)-m+0-1) U V
      convert T using 1 <;> congr 1 <;> linarith
    · by_cases K:k=0
      · subst k;simpa using diag1_low_zero_strict ((m:ℝ)-2) U
      · have K':1≤(k:ℝ):=by exact_mod_cast (show 1≤ k by omega)
        have E:(k:ℝ)+1+0≤ m:=by exact_mod_cast (show k+1+0≤ m by omega)
        have V:0≤(k:ℝ)-1:=by linarith
        have W:0≤(m:ℝ)-k-1-0:=by linarith
        have T:=diag1_low_pos_strict ((k:ℝ)-1) ((m:ℝ)-k-1-0) V W
        convert T using 1 <;> congr 1 <;> linarith
theorem diag1_no_zero (m k:ℕ)(hm:2≤ m):diag1 m k≠ 0:=
  (diag1_strict m k hm).ne' 
theorem diag2_high_above_strict (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0< diag2 (u+2) (u+2-1+1+t):=by
  have E:diag2 (u+2) (u+2-1+1+t)=(18*t^3*u^2 + 69*t^3*u + 63*t^3 + 36*t^2*u^3 + 249*t^2*u^2 + 549*t^2*u + 384*t^2 + 72*t*u^3 + 434*t*u^2 + 857*t*u + 551*t + 36*u^3 + 203*u^2 + 377*u + 230):=by unfold diag2 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag2_low_pos_strict (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0< diag2 (u+1+t+1+1) (u+1):=by
  have E:diag2 (u+1+t+1+1) (u+1)=(18*t^5 + 72*t^4*u + 216*t^4 + 90*t^3*u^2 + 609*t^3*u + 973*t^3 + 36*t^2*u^3 + 465*t^2*u^2 + 1757*t^2*u + 2032*t^2 + 72*t*u^3 + 670*t*u^2 + 2009*t*u + 1947*t + 36*u^3 + 295*u^2 + 789*u + 690):=by unfold diag2 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag2_low_zero_strict (u:ℝ)(hu:0≤ u):0< diag2 (u+2) (0):=by
  have E:diag2 (u+2) (0)=(18*u^5 + 144*u^4 + 454*u^3 + 704*u^2 + 536*u + 160):=by unfold diag2 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag2_strict (m k:ℕ)(hm:2≤ m)(off:k+1≠ m):0< diag2 m k:=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have U:0≤(m:ℝ)-2:=by linarith
  by_cases H:k+1=m
  · exact (off H).elim
  · by_cases H':m< k+1
    · have E:(m:ℝ)+1≤(k:ℝ)+1:=by exact_mod_cast (show m+1≤ k+1 by omega)
      have V:0≤(k:ℝ)-m+1-1:=by linarith
      have T:=diag2_high_above_strict ((m:ℝ)-2) ((k:ℝ)-m+1-1) U V
      convert T using 1 <;> congr 1 <;> linarith
    · by_cases K:k=0
      · subst k;simpa using diag2_low_zero_strict ((m:ℝ)-2) U
      · have K':1≤(k:ℝ):=by exact_mod_cast (show 1≤ k by omega)
        have E:(k:ℝ)+1+1≤ m:=by exact_mod_cast (show k+1+1≤ m by omega)
        have V:0≤(k:ℝ)-1:=by linarith
        have W:0≤(m:ℝ)-k-1-1:=by linarith
        have T:=diag2_low_pos_strict ((k:ℝ)-1) ((m:ℝ)-k-1-1) V W
        convert T using 1 <;> congr 1 <;> linarith
theorem diag2_zero_only (m k:ℕ)(hm:2≤ m)(h:diag2 m k=0):k+1=m:=by
  by_contra H
  have P:=diag2_strict m k hm H
  linarith
#print axioms diag0_strict
#print axioms diag1_strict
#print axioms diag2_strict
end
end MathProofs.CorrelationGapBlockMinimumGrid.R0
