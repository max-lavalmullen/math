import MathProofs.DecisionDispatchBiasedOddNorm
import MathProofs.DecisionDispatchBiasedLeading
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
def centeredSum (p:ℝ) (x:J→Bool):ℝ:=∑ i:J,centeredBit p (x i)
def centeredFraction (p:ℝ) (x:J→Bool):ℝ:=centeredSum p x/(Fintype.card J:ℝ)
theorem centered_sum_bounds (p:ℝ) (x:J→Bool): -(Fintype.card J:ℝ)*p≤centeredSum p x ∧ centeredSum p x≤(Fintype.card J:ℝ)*(1-p):=by
  unfold centeredSum
  constructor
  · calc
      _=∑ _i:J,-p:=by rw [sum_const,card_univ,nsmul_eq_mul];ring
      _≤_:=sum_le_sum fun i _=>by cases h:x i <;> simp [centeredBit,bernBit,h]
  · calc
      _≤∑ _i:J,(1-p):=by
        apply sum_le_sum;intro i _
        cases h:x i <;> simp [centeredBit,bernBit,h] <;> linarith
      _=_:=by rw [sum_const,card_univ,nsmul_eq_mul]
theorem centered_fraction_bounds (p:ℝ) (x:J→Bool) (hn:0<Fintype.card J):
    -p≤centeredFraction p x∧centeredFraction p x≤1-p:=by
  have N:0<(Fintype.card J:ℝ):=by exact_mod_cast hn
  obtain ⟨l,u⟩:=centered_sum_bounds p x
  unfold centeredFraction
  exact ⟨(le_div_iff₀ N).mpr (by linarith), (div_le_iff₀ N).mpr (by linarith)⟩
theorem biased_monic_norm (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k s:ℕ)
    (ps:∑ ω,μ ω=1) (M:biasedMoments p μ F k) (h:2*s≤k):
    ∑ ω,μ ω*(centeredMonic p s (F ω))^2 =
      (s.factorial:ℝ)^2*(Nat.choose (Fintype.card J) s:ℝ)*(p*(1-p))^s:=by
  calc
    _=(s.factorial:ℝ)^2*(∑ ω,μ ω*(centeredLevel p s (F ω))^2):=by
      rw [mul_sum];apply sum_congr rfl;intro ω _
      unfold centeredMonic;ring
    _=_:=by rw [biased_level_norm p μ F k s ps M h];ring
theorem biased_monic_tilted_norm (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k s:ℕ)
    (ps:∑ ω,μ ω=1) (M:biasedMoments p μ F k) (h:2*(s+1)+1≤k) (hs:s≤Fintype.card J):
    ∑ ω,μ ω*centeredSum p (F ω)*(centeredMonic p (s+1) (F ω))^2 =
      (1-2*p)*(s+1:ℕ)*((s+1).factorial:ℝ)^2*(Nat.choose (Fintype.card J) (s+1):ℝ)*(p*(1-p))^(s+1):=by
  calc
    _=((s+1).factorial:ℝ)^2*(∑ ω,μ ω*centeredSum p (F ω)*(centeredLevel p (s+1) (F ω))^2):=by
      rw [mul_sum];apply sum_congr rfl;intro ω _
      unfold centeredMonic;ring
    _=_:=by unfold centeredSum;rw [biased_odd_level_moment p μ F k s ps M h hs];ring
theorem squared_relative_lower (P A e:ℝ) (s:ℕ) (ha:A≠0) (he:0≤1-e)
    (h:|P/A^s-1|≤e): (1-e)^2*A^(2*s)≤P^2:=by
  have R:1-e≤P/A^s:=by linarith [(abs_le.mp h).1]
  have S: (1-e)^2≤(P/A^s)^2:=pow_le_pow_left₀ he R _
  rw [div_pow,←pow_mul] at S
  have V:0<A^(2*s):=by rw [show 2*s=s*2 by omega,pow_mul];exact sq_pos_of_ne_zero (pow_ne_zero _ ha)
  rw [show s*2=2*s by omega] at S
  exact (le_div_iff₀ V).mp S
/-- Direct finite tilted-square certificate; no compactness or fitted
asymptotic moment law is used in this bound. -/
theorem biased_odd_operational_upper (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k s:ℕ)
    (ps:∑ ω,μ ω=1) (M:biasedMoments p μ F k) (mn:∀ ω,0≤μ ω)
    (hk:2*(s+1)+1≤k) (hs:s+1≤Fintype.card J)
    (f:ℝ→ℝ) (c η C D:ℝ) (hc:0<c) (hn:0<Fintype.card J)
    (hp:0≤p) (hp1:p≤1) (hη:0≤η) (hη1:η≤1)
    (he:0≤1-biasedErr (s+1)*η)
    (H:∀ t,-p≤t→t≤1-p→0≤C+D*t)
    (zero:∀ t,|t|<c→f t=0)
    (major:∀ t,c≤|t|→f t≤(C+D*t)*t^(2*(s+1)))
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
        _≤K*((C+D*t ω)*(t ω)^(2*(s+1))):=mul_le_mul_of_nonneg_left (major _ h) Kn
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
#print axioms centered_fraction_bounds
#print axioms biased_monic_norm
#print axioms biased_monic_tilted_norm
#print axioms squared_relative_lower
#print axioms biased_odd_operational_upper
end
end DecisionDispatch
