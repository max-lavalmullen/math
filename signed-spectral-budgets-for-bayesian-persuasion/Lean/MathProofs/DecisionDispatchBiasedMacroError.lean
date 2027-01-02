import MathProofs.DecisionDispatchBiasedOperationalUpper
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
def biasedMacroEta (c n:ℝ):ℝ:=1/(c*n)+1/(c^2*n)
theorem macro_bias_eta_both (p c:ℝ) (hp:0≤p) (hp1:p≤1) (hc:0<c)
    (hn:0<Fintype.card J) (x:J→Bool) (h:c≤|centeredFraction p x|):
    |(1-2*p)/centeredSum p x|≤biasedMacroEta c (Fintype.card J) ∧
    p*(1-p)*(Fintype.card J:ℝ)/(centeredSum p x)^2≤biasedMacroEta c (Fintype.card J):=by
  let n:ℝ:=Fintype.card J
  have np:0<n:=by unfold n;exact_mod_cast hn
  let A:=centeredSum p x
  have hA:c*n≤|A|:=by
    change c≤|(A/n)| at h
    rw [abs_div,abs_of_pos np] at h
    exact (le_div_iff₀ np).mp h
  have ca:0<c*n:=mul_pos hc np
  have an:0 < |A|:=ca.trans_le hA
  have Q:0≤p*(1-p):=mul_nonneg hp (sub_nonneg.mpr hp1)
  have Q1:p*(1-p)≤1:=by nlinarith [sq_nonneg p]
  have H1:|1-2*p|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
  have H2:(c*n)^2≤A^2:=by
    rw [←sq_abs A];exact pow_le_pow_left₀ ca.le hA _
  have AP:0<A^2:=by exact sq_pos_of_ne_zero (abs_pos.mp an)
  constructor
  · change |(1-2*p)/A|≤biasedMacroEta c n
    rw [abs_div]
    calc
      _≤1 / |A|:=div_le_div_of_nonneg_right H1 an.le
      _≤1/(c*n):=one_div_le_one_div_of_le ca hA
      _≤_:=by
        unfold biasedMacroEta
        have Z:0≤1/(c^2*n):=by positivity
        linarith
  · change p*(1-p)*n/A^2≤biasedMacroEta c n
    calc
      _≤n/A^2:=div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right Q1 np.le]) AP.le
      _≤n/(c*n)^2:=div_le_div_of_nonneg_left np.le (by positivity) H2
      _=1/(c^2*n):=by field_simp [hc.ne',np.ne'];ring
      _≤_:=by
        unfold biasedMacroEta
        have Z:0≤1/(c*n):=by positivity
        linarith
#print axioms macro_bias_eta_both
end
end DecisionDispatch
