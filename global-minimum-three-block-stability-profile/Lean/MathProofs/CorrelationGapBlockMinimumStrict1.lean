import MathProofs.CorrelationGapBlockMinimumResidue1
namespace MathProofs.CorrelationGapBlockMinimumGrid.R1
noncomputable section
set_option maxHeartbeats 0
theorem diag0_high_above_strict (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0< diag0 (u+2) (u+2-0+1+t):=by
  have E:diag0 (u+2) (u+2-0+1+t)=(18*t^3*u^2 + 75*t^3*u + 75*t^3 + 36*t^2*u^3 + 273*t^2*u^2 + 660*t^2*u + 507*t^2 + 48*t*u^3 + 336*t*u^2 + 759*t*u + 549*t + 12*u^3 + 81*u^2 + 174*u + 117):=by unfold diag0 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag0_low_pos_strict (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0< diag0 (u+1+t+1+0) (u+1):=by
  have E:diag0 (u+1+t+1+0) (u+1)=(18*t^5 + 72*t^4*u + 186*t^4 + 90*t^3*u^2 + 543*t^3*u + 735*t^3 + 36*t^2*u^3 + 453*t^2*u^2 + 1470*t^2*u + 1395*t^2 + 96*t*u^3 + 720*t*u^2 + 1695*t*u + 1275*t + 60*u^3 + 357*u^2 + 696*u + 447):=by unfold diag0 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag0_low_zero_strict (u:ℝ)(hu:0≤ u):0< diag0 (u+2) (0):=by
  have E:diag0 (u+2) (0)=(18*u^5 + 204*u^4 + 918*u^3 + 2052*u^2 + 2280*u + 1008):=by unfold diag0 scaled den an bn cn dn;ring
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
theorem diag1_high_above_strict (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0< diag1 (u+2) (u+2-0+1+t):=by
  have E:diag1 (u+2) (u+2-0+1+t)=(18*t^3*u^2 + 75*t^3*u + 75*t^3 + 36*t^2*u^3 + 291*t^2*u^2 + 735*t^2*u + 582*t^2 + 72*t*u^3 + 518*t*u^2 + 1199*t*u + 887*t + 36*u^3 + 245*u^2 + 539*u + 380):=by unfold diag1 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag1_low_pos_strict (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0< diag1 (u+1+t+1+0) (u+1):=by
  have E:diag1 (u+1+t+1+0) (u+1)=(18*t^5 + 72*t^4*u + 180*t^4 + 90*t^3*u^2 + 507*t^3*u + 676*t^3 + 36*t^2*u^3 + 399*t^2*u^2 + 1253*t^2*u + 1202*t^2 + 72*t*u^3 + 538*t*u^2 + 1299*t*u + 1022*t + 36*u^3 + 229*u^2 + 481*u + 334):=by unfold diag1 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag1_low_zero_strict (u:ℝ)(hu:0≤ u):0< diag1 (u+2) (0):=by
  have E:diag1 (u+2) (0)=(18*u^5 + 198*u^4 + 871*u^3 + 1917*u^2 + 2112*u + 932):=by unfold diag1 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag1_strict (m k:ℕ)(hm:2≤ m)(off:k+0≠ m):0< diag1 m k:=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have U:0≤(m:ℝ)-2:=by linarith
  by_cases H:k+0=m
  · exact (off H).elim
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
theorem diag1_zero_only (m k:ℕ)(hm:2≤ m)(h:diag1 m k=0):k+0=m:=by
  by_contra H
  have P:=diag1_strict m k hm H
  linarith
theorem diag2_high_exact_strict (u:ℝ)(hu:0≤ u):0< diag2 (u+2) (u+2-0):=by
  have E:diag2 (u+2) (u+2-0)=(4*u^3 + 21*u^2 + 33*u + 14):=by unfold diag2 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag2_high_above_strict (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0< diag2 (u+2) (u+2-0+1+t):=by
  have E:diag2 (u+2) (u+2-0+1+t)=(18*t^3*u^2 + 75*t^3*u + 75*t^3 + 36*t^2*u^3 + 309*t^2*u^2 + 810*t^2*u + 657*t^2 + 96*t*u^3 + 718*t*u^2 + 1714*t*u + 1300*t + 64*u^3 + 448*u^2 + 1012*u + 732):=by unfold diag2 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag2_low_pos_strict (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0< diag2 (u+1+t+1+0) (u+1):=by
  have E:diag2 (u+1+t+1+0) (u+1)=(18*t^5 + 72*t^4*u + 174*t^4 + 90*t^3*u^2 + 471*t^3*u + 603*t^3 + 36*t^2*u^3 + 345*t^2*u^2 + 1012*t^2*u + 937*t^2 + 48*t*u^3 + 350*t*u^2 + 834*t*u + 652*t + 16*u^3 + 104*u^2 + 224*u + 160):=by unfold diag2 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag2_low_zero_strict (u:ℝ)(hu:0≤ u):0< diag2 (u+2) (0):=by
  have E:diag2 (u+2) (0)=(18*u^5 + 192*u^4 + 810*u^3 + 1692*u^2 + 1752*u + 720):=by unfold diag2 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag2_strict (m k:ℕ)(hm:2≤ m):0< diag2 m k:=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have U:0≤(m:ℝ)-2:=by linarith
  by_cases H:k+0=m
  · have E:(k:ℝ)+0=m:=by exact_mod_cast H
    have T:=diag2_high_exact_strict ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith
  · by_cases H':m< k+0
    · have E:(m:ℝ)+1≤(k:ℝ)+0:=by exact_mod_cast (show m+1≤ k+0 by omega)
      have V:0≤(k:ℝ)-m+0-1:=by linarith
      have T:=diag2_high_above_strict ((m:ℝ)-2) ((k:ℝ)-m+0-1) U V
      convert T using 1 <;> congr 1 <;> linarith
    · by_cases K:k=0
      · subst k;simpa using diag2_low_zero_strict ((m:ℝ)-2) U
      · have K':1≤(k:ℝ):=by exact_mod_cast (show 1≤ k by omega)
        have E:(k:ℝ)+1+0≤ m:=by exact_mod_cast (show k+1+0≤ m by omega)
        have V:0≤(k:ℝ)-1:=by linarith
        have W:0≤(m:ℝ)-k-1-0:=by linarith
        have T:=diag2_low_pos_strict ((k:ℝ)-1) ((m:ℝ)-k-1-0) V W
        convert T using 1 <;> congr 1 <;> linarith
theorem diag2_no_zero (m k:ℕ)(hm:2≤ m):diag2 m k≠ 0:=
  (diag2_strict m k hm).ne' 
#print axioms diag0_strict
#print axioms diag1_strict
#print axioms diag2_strict
end
end MathProofs.CorrelationGapBlockMinimumGrid.R1
