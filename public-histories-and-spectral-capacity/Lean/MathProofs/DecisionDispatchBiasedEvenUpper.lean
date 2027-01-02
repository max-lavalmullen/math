import MathProofs.DecisionDispatchBiasedMacroError
import Mathlib.Data.Nat.Choose.Bounds
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
theorem biased_even_operational_upper (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k s:ℕ)
    (ps:∑ ω,μ ω=1) (M:biasedMoments p μ F k) (mn:∀ ω,0≤μ ω)
    (hk:2*s≤k) (hs:s≤Fintype.card J)
    (f:ℝ→ℝ) (c η C:ℝ) (hc:0<c) (hn:0<Fintype.card J)
    (hp:0≤p) (hp1:p≤1) (hη:0≤η) (hη1:η≤1)
    (he:0≤1-biasedErr s*η) (hC:0≤C)
    (zero:∀ t,|t|<c→f t=0)
    (major:∀ t,-p≤t→t≤1-p→c≤|t|→f t≤C*t^(2*s))
    (hD:∀ ω,c≤|centeredFraction p (F ω)|→|(1-2*p)/centeredSum p (F ω)|≤η)
    (hV:∀ ω,c≤|centeredFraction p (F ω)|→p*(1-p)*(Fintype.card J:ℝ)/(centeredSum p (F ω))^2≤η):
    (1-biasedErr s*η)^2*(Fintype.card J:ℝ)^(2*s)*
      (∑ ω,μ ω*f (centeredFraction p (F ω)))≤
      (s.factorial:ℝ)^2*(Nat.choose (Fintype.card J) s:ℝ)*(p*(1-p))^s*C :=by
  let n:ℝ:=Fintype.card J
  have np:0<n:=by unfold n;exact_mod_cast hn
  let A:Ω→ℝ:=fun ω=>centeredSum p (F ω)
  let t:Ω→ℝ:=fun ω=>centeredFraction p (F ω)
  let P:Ω→ℝ:=fun ω=>centeredMonic p s (F ω)
  let e:ℝ:=biasedErr s*η
  let K:ℝ:=(1-e)^2*n^(2*s)
  have Kn:0≤K:=by unfold K;positivity
  have V(ω:Ω): K*f (t ω)≤C*(P ω)^2:=by
    obtain ⟨l,u⟩:=centered_fraction_bounds p (F ω) hn
    by_cases h:c≤|t ω|
    · have an:A ω≠0:=by
        intro z
        have T:t ω=0:=by change A ω/n=0;rw [z,zero_div]
        rw [T,abs_zero] at h;linarith
      have R:=centered_monic_relative p hp hp1 s (F ω) hs (A ω) rfl an η hη hη1 (hD ω h) (hV ω h)
      have S:=squared_relative_lower (P ω) (A ω) e s an he R
      have cancel: K*(t ω)^(2*s)=(1-e)^2*(A ω)^(2*s):=by
        change (1-e)^2*n^(2*s)*(A ω/n)^(2*s)=_
        rw [div_pow];field_simp [np.ne'];ring
      calc
        _≤K*(C*(t ω)^(2*s)):=mul_le_mul_of_nonneg_left (major _ l u h) Kn
        _=C*(K*(t ω)^(2*s)):=by ring
        _≤_:=mul_le_mul_of_nonneg_left (by rw [cancel];exact S) hC
    · rw [zero _ (lt_of_not_ge h),mul_zero];positivity
  have E: K*(∑ ω,μ ω*f (t ω))≤C*(∑ ω,μ ω*(P ω)^2):=by
    rw [mul_sum,mul_sum]
    apply sum_le_sum;intro ω _
    rw [show K*(μ ω*f (t ω))=μ ω*(K*f (t ω)) by ring,
      show C*(μ ω*(P ω)^2)=μ ω*(C*(P ω)^2) by ring]
    exact mul_le_mul_of_nonneg_left (V ω) (mn ω)
  have N:=biased_monic_norm p μ F k s ps M hk
  change (∑ ω,μ ω*(P ω)^2)=_ at N
  rw [N] at E
  convert E using 1 <;> ring
theorem biased_odd_operational_upper_domain (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k s:ℕ)
    (ps:∑ ω,μ ω=1) (M:biasedMoments p μ F k) (mn:∀ ω,0≤μ ω)
    (hk:2*(s+1)+1≤k) (hs:s+1≤Fintype.card J)
    (f:ℝ→ℝ) (c η C D:ℝ) (hc:0<c) (hn:0<Fintype.card J)
    (hp:0≤p) (hp1:p≤1) (hη:0≤η) (hη1:η≤1)
    (he:0≤1-biasedErr (s+1)*η)
    (H:∀ t,-p≤t→t≤1-p→0≤C+D*t)
    (zero:∀ t,|t|<c→f t=0)
    (major:∀ t,-p≤t→t≤1-p→c≤|t|→f t≤(C+D*t)*t^(2*(s+1)))
    (hD:∀ ω,c≤|centeredFraction p (F ω)|→|(1-2*p)/centeredSum p (F ω)|≤η)
    (hV:∀ ω,c≤|centeredFraction p (F ω)|→p*(1-p)*(Fintype.card J:ℝ)/(centeredSum p (F ω))^2≤η):
    (1-biasedErr (s+1)*η)^2*(Fintype.card J:ℝ)^(2*(s+1))*
      (∑ ω,μ ω*f (centeredFraction p (F ω)))≤
      ((s+1).factorial:ℝ)^2*(Nat.choose (Fintype.card J) (s+1):ℝ)*(p*(1-p))^(s+1)*
        (C+D*((1-2*p)*(s+1:ℕ)/(Fintype.card J:ℝ))) :=by
  let n:ℝ:=Fintype.card J
  have np:0<n:=by unfold n;exact_mod_cast hn
  let A:Ω→ℝ:=fun ω=>centeredSum p (F ω)
  let t:Ω→ℝ:=fun ω=>centeredFraction p (F ω)
  let P:Ω→ℝ:=fun ω=>centeredMonic p (s+1) (F ω)
  let e:ℝ:=biasedErr (s+1)*η
  let K:ℝ:=(1-e)^2*n^(2*(s+1))
  have Kn:0≤K:=by unfold K;positivity
  have V(ω:Ω): K*f (t ω)≤(C+D*t ω)*(P ω)^2:=by
    obtain ⟨l,u⟩:=centered_fraction_bounds p (F ω) hn
    have hC:0≤C+D*t ω:=H _ l u
    by_cases h:c≤|t ω|
    · have an:A ω≠0:=by
        intro z
        have T:t ω=0:=by change A ω/n=0;rw [z,zero_div]
        rw [T,abs_zero] at h;linarith
      have R:=centered_monic_relative p hp hp1 (s+1) (F ω) hs (A ω) rfl an η hη hη1 (hD ω h) (hV ω h)
      have S:=squared_relative_lower (P ω) (A ω) e (s+1) an he R
      have cancel: K*(t ω)^(2*(s+1))=(1-e)^2*(A ω)^(2*(s+1)):=by
        change (1-e)^2*n^(2*(s+1))*(A ω/n)^(2*(s+1))=_
        rw [div_pow];field_simp [np.ne'];ring
      calc
        _≤K*((C+D*t ω)*(t ω)^(2*(s+1))):=mul_le_mul_of_nonneg_left (major _ l u h) Kn
        _=(C+D*t ω)*(K*(t ω)^(2*(s+1))):=by ring
        _≤_:=mul_le_mul_of_nonneg_left (by rw [cancel];exact S) hC
    · rw [zero _ (lt_of_not_ge h),mul_zero];positivity
  have E: K*(∑ ω,μ ω*f (t ω))≤∑ ω,μ ω*((C+D*t ω)*(P ω)^2):=by
    rw [mul_sum]
    apply sum_le_sum;intro ω _
    rw [show K*(μ ω*f (t ω))=μ ω*(K*f (t ω)) by ring]
    exact mul_le_mul_of_nonneg_left (V ω) (mn ω)
  have N:=biased_monic_norm p μ F k (s+1) ps M (by omega)
  have T:=biased_monic_tilted_norm p μ F k s ps M hk (by omega)
  change (∑ ω,μ ω*(P ω)^2)=_ at N
  change (∑ ω,μ ω*A ω*(P ω)^2)=_ at T
  have R:(∑ ω,μ ω*((C+D*t ω)*(P ω)^2))=
    C*(∑ ω,μ ω*(P ω)^2)+(D/n)*(∑ ω,μ ω*A ω*(P ω)^2):=by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro ω _
    change μ ω*((C+D*(A ω/n))*(P ω)^2)=_
    ring
  rw [R,N,T] at E
  change _≤_ at E
  convert E using 1 <;> ring
#print axioms biased_odd_operational_upper_domain
#print axioms biased_even_operational_upper
end
end DecisionDispatch
