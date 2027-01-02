import MathProofs.DecisionDispatchBiasedEvenUpper
namespace DecisionDispatch
open Finset
noncomputable section
theorem biased_square_relative_error (P A e:ℝ) (s:ℕ) (ane:A≠0) (en:0 ≤ e) (e1:e<1)
    (H:|P/A^s-1| ≤ e):
    |P^2-A^(2*s)| ≤ e*(2+e)/(1-e)^2*P^2:=by
  let z:=P/A^s
  have D:A^s≠0:=pow_ne_zero _ ane
  have zA:z*A^s=P:=div_mul_cancel₀ _ D
  have E:|z+1| ≤ 2+e:=by
    calc
      _=|(z-1)+2|:=by congr 1;ring
      _ ≤ |z-1|+|(2:ℝ)|:=abs_add_le _ _
      _ ≤ _:=by norm_num;linarith
  have R:|z^2-1| ≤ e*(2+e):=by
    rw [show z^2-1=(z-1)*(z+1) by ring,abs_mul]
    exact mul_le_mul H E (abs_nonneg _) en
  have N:0 ≤ A^(2*s):=by rw [show 2*s=s*2 by omega,pow_mul];positivity
  have M:(1-e)^2*A^(2*s) ≤ P^2:=squared_relative_lower P A e s ane (by linarith) H
  have M':A^(2*s) ≤ P^2/(1-e)^2:=(le_div_iff₀ (sq_pos_of_pos (by linarith))).mpr (by simpa [mul_comm] using M)
  calc
    _=|A^(2*s)*(z^2-1)|:=by
      congr 1
      rw [show 2*s=s*2 by omega,pow_mul]
      nlinarith [congrArg (fun t:ℝ=>t^2) zA]
    _=A^(2*s)*|z^2-1|:=by rw [abs_mul,abs_of_nonneg N]
    _ ≤ A^(2*s)*(e*(2+e)):=mul_le_mul_of_nonneg_left R N
    _ ≤ (P^2/(1-e)^2)*(e*(2+e)):=mul_le_mul_of_nonneg_right M' (by positivity)
    _=_:=by ring
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
/-- One common nonnegative spectral-square weighted measure approximates
all signed localized macroscopic payoffs. This avoids assuming that an
optimal affine majorant is nonnegative outside the zero neighborhood. -/
theorem biased_weighted_payoff_approximation (p:ℝ) (μ:Ω  →  ℝ) (F:Ω  →  J  →  Bool) (k s:ℕ)
    (ps:∑ ω,μ ω=1) (M:biasedMoments p μ F k) (mn:∀ ω,0 ≤ μ ω)
    (hk:2*s ≤ k) (hs:s ≤ Fintype.card J) (hn:0<Fintype.card J)
    (hp:0 ≤ p) (hp1:p ≤ 1) (c η C:ℝ) (hc:0<c) (hη:0 ≤ η) (hη1:η ≤ 1)
    (en:0 ≤ biasedErr s*η) (small:biasedErr s*η<1) (Cp:0 ≤ C)
    (g:ℝ  →  ℝ) (zero:∀ t,|t|<c  →  g t=0)
    (bound:∀ t,-p ≤ t  →  t ≤ 1-p  →  |g t| ≤ C)
    (hD:∀ ω,c ≤ |centeredFraction p (F ω)|  →  |(1-2*p)/centeredSum p (F ω)| ≤ η)
    (hV:∀ ω,c ≤ |centeredFraction p (F ω)|  →  p*(1-p)*(Fintype.card J:ℝ)/(centeredSum p (F ω))^2 ≤ η):
    |(Fintype.card J:ℝ)^s*
       (∑ ω,μ ω*(centeredFraction p (F ω))^(2*s)*g (centeredFraction p (F ω)))-
       ∑ ω,μ ω*(centeredMonic p s (F ω))^2/(Fintype.card J:ℝ)^s*g (centeredFraction p (F ω))|
       ≤  C*(biasedErr s*η*(2+biasedErr s*η)/(1-biasedErr s*η)^2)*
         (s.factorial:ℝ)*(p*(1-p))^s :=by
  let n:ℝ:=Fintype.card J
  let e:=biasedErr s*η
  let δ:=e*(2+e)/(1-e)^2
  let t(ω:Ω):ℝ:=centeredFraction p (F ω)
  let A(ω:Ω):ℝ:=centeredSum p (F ω)
  let P(ω:Ω):ℝ:=centeredMonic p s (F ω)
  have N:0<n:=by unfold n;exact_mod_cast hn
  have d:0 ≤ δ:=by unfold δ;positivity
  have E(ω:Ω):|n^s*(μ ω*(t ω)^(2*s)*g (t ω))-μ ω*(P ω)^2/n^s*g (t ω)|
       ≤  C*δ*(μ ω*(P ω)^2/n^s):=by
    obtain ⟨l,u⟩:=centered_fraction_bounds p (F ω) hn
    by_cases h:c ≤ |t ω|
    · have an:A ω≠0:=by
        intro z
        have T:t ω=0:=by change A ω/n=0;rw [z,zero_div]
        rw [T,abs_zero] at h;linarith
      have R:=centered_monic_relative p hp hp1 s (F ω) hs (A ω) rfl an η hη hη1 (hD ω h) (hV ω h)
      have V:=biased_square_relative_error (P ω) (A ω) e s an en small R
      have W:n^s*(μ ω*(t ω)^(2*s)*g (t ω))-μ ω*(P ω)^2/n^s*g (t ω)=
          (μ ω/n^s)*g (t ω)*(A ω^(2*s)-(P ω)^2):=by
        change n^s*(μ ω*(A ω/n)^(2*s)*g (t ω))-_ =_
        rw [div_pow,show 2*s=s+s by omega,pow_add n]
        field_simp [N.ne'];ring
      rw [W,abs_mul,abs_mul,abs_of_nonneg (div_nonneg (mn ω) (by positivity)),abs_sub_comm (A ω^(2*s)) (P ω^2)]
      calc
        _ ≤ (μ ω/n^s)*C*(δ*(P ω)^2):=mul_le_mul
          (mul_le_mul_of_nonneg_left (bound _ l u) (div_nonneg (mn ω) (pow_nonneg N.le _))) V (abs_nonneg _) (mul_nonneg (div_nonneg (mn ω) (pow_nonneg N.le _)) Cp)
        _=_:=by ring
    · rw [zero _ (lt_of_not_ge h)];simp
      exact mul_nonneg (mul_nonneg Cp d) (div_nonneg (mul_nonneg (mn ω) (sq_nonneg _)) (pow_nonneg N.le _))
  have H: |n^s*(∑ ω,μ ω*(t ω)^(2*s)*g (t ω))-
      ∑ ω,μ ω*(P ω)^2/n^s*g (t ω)| ≤  C*δ*(∑ ω,μ ω*(P ω)^2/n^s):=by
    rw [mul_sum,←sum_sub_distrib,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _=>E ω)
  have norm:=biased_monic_norm p μ F k s ps M hk
  have B:(∑ ω,μ ω*(P ω)^2/n^s) ≤ (s.factorial:ℝ)*(p*(1-p))^s:=by
    rw [←sum_div]
    change (∑ ω,μ ω*(P ω)^2)=_ at norm
    rw [norm]
    have Q:(Nat.choose (Fintype.card J) s:ℝ) ≤ n^s/(s.factorial:ℝ):=Nat.choose_le_pow_div (α:=ℝ) s _
    have fp:0<(s.factorial:ℝ):=by positivity
    have vv:0 ≤ p*(1-p):=mul_nonneg hp (sub_nonneg.mpr hp1)
    calc
      _=((Nat.choose (Fintype.card J) s:ℝ)*((s.factorial:ℝ)^2*(p*(1-p))^s))/n^s:=by ring
      _ ≤ ((n^s/(s.factorial:ℝ))*((s.factorial:ℝ)^2*(p*(1-p))^s))/n^s:=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Q (by positivity)) (by positivity)
      _=_:=by field_simp [N.ne',fp.ne'];ring
  exact H.trans (by simpa [mul_assoc,δ,e] using mul_le_mul_of_nonneg_left B (mul_nonneg Cp d))
#print axioms biased_square_relative_error
#print axioms biased_weighted_payoff_approximation
end
end DecisionDispatch
