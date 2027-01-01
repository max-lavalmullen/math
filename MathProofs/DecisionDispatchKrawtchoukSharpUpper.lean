import MathProofs.DecisionDispatchKrawtchoukScaled
import MathProofs.DecisionDispatchKrawtchoukMajorant
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω U : Type} [Fintype J] [DecidableEq J] [Fintype Ω] [DecidableEq Ω] [Fintype U]
/-- A finite sharpened upper bound. The scalar monomial excess ratio may be
bounded by an explicit calculus maximum; the multiplier comes from a
Krawtchouk square rather than the larger raw even moment. -/
theorem sharp_level_majorant (s:ℕ) (hs:s≤Fintype.card J) (hn:0<Fintype.card J)
    (r d C η:ℝ) (hr:0<r) (hd:0<d) (hc:0≤C)
    (hη:0≤η) (hη1:η≤1) (Hη:(Fintype.card J:ℝ)*r^2/d^2≤η)
    (small:walshErr s*η<1)
    (point:∀ x:J→Bool,((Fintype.card J:ℝ)-factMagnitude x)*max (r*factMagnitude x-d) 0/(Fintype.card J:ℝ)
      ≤ C*(factMagnitude x)^(2*s)):
    ∀ x:J→Bool,((Fintype.card J:ℝ)-factMagnitude x)*max (r*factMagnitude x-d) 0/(Fintype.card J:ℝ)
      ≤ (C*(s.factorial:ℝ)^2/(1-walshErr s*η)^2)*(levelWalsh s x)^2:=by
  intro x
  let a:=∑ i:J,bitSign (x i)
  let δ:=walshErr s*η
  have p:0<1-δ:=by dsimp [δ];linarith
  by_cases act:0<r*factMagnitude x-d
  · have K:d/r<factMagnitude x:=(div_lt_iff₀ hr).mpr (by nlinarith)
    have ak:factMagnitude x=|a|:=rfl
    have ap:0 < |a| :=by rw [←ak];exact (div_pos hd hr).trans K
    have an:a≠0:=abs_pos.mp ap
    have sq:(d/r)^2≤a^2:=by rw [←sq_abs a];nlinarith [K,div_nonneg hd.le hr.le]
    have E:(Fintype.card J:ℝ)/a^2≤η:=by
      calc
        _ ≤ (Fintype.card J:ℝ)/(d/r)^2:=div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (div_pos hd hr)) sq
        _ = (Fintype.card J:ℝ)*r^2/d^2:=by field_simp <;> ring
        _≤η:=Hη
    have B:=scaled_walsh_relative s x hs a rfl an η hη hη1 E
    have lower:1-δ≤scaledWalsh s x/a^s:=by have h:=neg_abs_le (scaledWalsh s x/a^s-1);dsimp [δ];linarith
    have rr:0≤scaledWalsh s x/a^s:=p.le.trans lower
    have S:(1-δ)^2≤(scaledWalsh s x/a^s)^2:=by nlinarith
    rw [div_pow] at S
    have AA:(a^s)^2≠0:=pow_ne_zero _ (pow_ne_zero _ an)
    have ap2:0<(a^s)^2:=sq_pos_of_ne_zero (pow_ne_zero _ an)
    have T: (1-δ)^2*(a^s)^2≤(scaledWalsh s x)^2:=(le_div_iff₀ ap2).mp S
    have V:(factMagnitude x)^(2*s)=(a^s)^2:=by
      rw [ak,pow_mul,sq_abs,←pow_mul,←pow_mul]
      congr 1
      omega
    calc
      _≤C*(factMagnitude x)^(2*s):=point x
      _≤C*((scaledWalsh s x)^2/(1-δ)^2):=by rw [V];apply mul_le_mul_of_nonneg_left _ hc;apply (le_div_iff₀ (sq_pos_of_pos p)).mpr;linarith [T]
      _=_:=by unfold scaledWalsh δ;ring
  · rw [max_eq_right (le_of_not_gt act),mul_zero,zero_div]
    positivity
/-- Normalize the one-dimensional calculus bound to a unit interval,
then carry the sharp orthogonal-polynomial norm through the actual stochastic
protocol. The scalar constant A need not depend on dimension except through the channel. -/
theorem operational_sharp_level_upper (k s:ℕ) (ks:2*s ≤ k) (k2:2 ≤ k)
    (hs:s ≤ Fintype.card J) (hn:0 < Fintype.card J)
    (r d A η:ℝ) (hr:0 < r) (hd:0 < d) (ha:0 ≤ A)
    (mass:d+(Fintype.card J:ℝ)*r=1)
    (hη:0 ≤ η) (hη1:η ≤ 1) (Hη:(Fintype.card J:ℝ)*r^2/d^2 ≤ η)
    (small:walshErr s*η < 1)
    (scalar:∀ θ:ℝ,0 ≤ θ→θ ≤ 1→
      (1-θ)*max ((Fintype.card J:ℝ)*r*θ-d) 0 ≤ A*θ^(2*s))
    (μ:Ω→ℝ) (F:Ω→J→Bool) (mn:∀ i,0 ≤ μ i) (ms:∑ i,μ i=1)
    (M:marginalUniform μ F k) (t:U→KnownRows J Ω) (w:U→ℝ) (wn:∀ u,0 ≤ w u) (ws:∑ u,w u=1):
    (∑ u,w u*knownRandomSuccess μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F (t u)) ≤
      (1+d+r+(A/(Fintype.card J:ℝ)^(2*s))*(s.factorial:ℝ)^2/(1-walshErr s*η)^2*
        (Nat.choose (Fintype.card J) s:ℝ))/2:=by
  let n:ℝ:=Fintype.card J
  have N:0 < n:=by dsimp [n];exact_mod_cast hn
  have P:∀ x:J→Bool,(n-factMagnitude x)*max (r*factMagnitude x-d) 0/n ≤
      (A/n^(2*s))*(factMagnitude x)^(2*s):=by
    intro x
    let θ:=factMagnitude x/n
    have B:=fact_magnitude_bounds x
    have θ0:0 ≤ θ:=div_nonneg B.1 N.le
    have θ1:θ ≤ 1:=(div_le_iff₀ N).mpr (by simpa [n] using B.2)
    have H:=scalar θ θ0 θ1
    have E:θ*n=factMagnitude x:=div_mul_cancel₀ _ N.ne'
    have G:n*r*θ=r*factMagnitude x:=by
      calc
        _=r*(θ*n):=by ring
        _=_:=by rw [E]
    change (1-θ)*max (n*r*θ-d) 0 ≤ A*θ^(2*s) at H
    rw [G] at H
    have T:1-θ=(n-factMagnitude x)/n:=by unfold θ;field_simp <;> ring
    rw [T] at H
    unfold θ at H
    rw [div_pow] at H
    convert H using 1 <;> ring
  have Q:=sharp_level_majorant (J:=J) s hs hn r d (A/n^(2*s)) η hr hd (div_nonneg ha (pow_nonneg N.le _)) hη hη1 Hη small P
  exact operational_level_walsh_majorant k s ks k2 hn r d _ hr.le hd.le mass Q μ F mn ms M t w wn ws
#print axioms operational_sharp_level_upper
#print axioms sharp_level_majorant
end
end DecisionDispatch
