import MathProofs.DecisionDispatchOddDensity
import MathProofs.DecisionDispatchBaselineDegree
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
theorem omit_coeff_symmetric (r d:ℝ) (i j:J):
    walshCoeff (factScore (J:=J) r d) (omitSet i)=
    walshCoeff (factScore (J:=J) r d) (omitSet j):=by
  let τ:=Equiv.swap i j
  have H(x:J→Bool):factScore r d (fun a=>x (τ a))=factScore r d x:=by
    unfold factScore factMagnitude
    rw [Equiv.sum_comp τ (fun a=>bitSign (x a))]
  have W(x:J→Bool):walsh univ (fun a=>x (τ a))=walsh univ x:=by
    unfold walsh
    exact Equiv.prod_comp τ (fun a=>bitSign (x a))
  have O(x:J→Bool):omitChar i (fun a=>x (τ a))=omitChar j x:=by
    rw [omit_char_formula,omit_char_formula,W]
    have E:τ i=j:=Equiv.swap_apply_left i j
    rw [E]
  unfold walshCoeff
  have Q(x:J→Bool):(Equiv.arrowCongr τ (Equiv.refl Bool)) x=(fun a=>x (τ a)):=by
    funext a;simp [τ]
  -- This transposition swaps j to i in the opposite omitted term.
  have A(x:J→Bool):omitChar j (fun a=>x (τ a))=omitChar i x:=by
    rw [omit_char_formula,omit_char_formula,W]
    have T:τ j=i:=Equiv.swap_apply_right i j
    rw [T]
  have EE:=Equiv.sum_comp (Equiv.arrowCongr τ (Equiv.refl Bool)) (fun x:J→Bool=>factScore r d x*omitChar j x)
  simp_rw [Q,H,A] at EE
  exact congrArg (fun a:ℝ=>a/(Fintype.card (J→Bool):ℝ)) EE
def oddTilt (c:ℝ) (x:J→Bool):ℝ:=uniformFacts x*(1+c*omitSum x)
theorem odd_tilt_moment (c:ℝ) (S:Finset J):
    (∑ x:J→Bool,oddTilt c x*walsh S x)=
      (if S=∅ then 1 else 0)+c*(∑ i:J,if omitSet i=S then 1 else 0):=by
  unfold oddTilt omitSum
  calc
    _ = ∑ x:J→Bool,(uniformFacts x*walsh S x+c*(∑ i:J,uniformFacts x*walsh (omitSet i) x*walsh S x)):=by
      apply sum_congr rfl;intro x _
      rw [←sum_mul,←mul_sum]
      unfold omitChar omitSet
      ring
    _ = _:=by
      rw [sum_add_distrib,←mul_sum,sum_comm]
      simp_rw [walsh_uniform_orthogonal]
      have H:=walsh_uniform_orthogonal S (∅:Finset J)
      simpa [walsh,remainingMoment] using congrArg (fun z:ℝ=>z+c* (∑ i:J,if omitSet i=S then 1 else 0)) H
theorem odd_tilt_positive (n:ℕ) (hn:Fintype.card J=2*n+1) (hm:1 ≤ n) (c:ℝ)
    (hc:-1/(Fintype.card J:ℝ)≤c ∧ c≤1/((Fintype.card J:ℝ)-2)):
    ∀ x:J→Bool,0≤oddTilt c x := by
  intro x
  have N:0<(Fintype.card J:ℝ):=by exact_mod_cast (show 0<Fintype.card J by omega)
  have P:0<(Fintype.card J:ℝ)-2:=by
    have Q:(2:ℝ)<(Fintype.card J:ℝ):=by exact_mod_cast (show 2<Fintype.card J by omega)
    linarith
  obtain ⟨lo,hi⟩:=omit_sum_bounds n hn x
  unfold oddTilt
  apply mul_nonneg (by unfold uniformFacts;positivity)
  by_cases C:0≤c
  · have hc':c*((Fintype.card J:ℝ)-2)≤1:=(le_div_iff₀ P).mp hc.2
    nlinarith [mul_le_mul_of_nonneg_left lo C]
  · have hc':-1≤c*(Fintype.card J:ℝ):=(div_le_iff₀ N).mp hc.1
    nlinarith [mul_le_mul_of_nonpos_left hi (le_of_not_ge C)]
theorem odd_tilt_low_moments (n k:ℕ) (hn:Fintype.card J=2*n+1) (hm:1 ≤ n) (hk:k < 2*n)
    (c:ℝ) (hc:-1/(Fintype.card J:ℝ)≤c ∧ c≤1/((Fintype.card J:ℝ)-2)):
    WalshClass (lowFamily k) (oddTilt (J:=J) c) (fun (x:J→Bool) i=>x i) := by
  refine ⟨odd_tilt_positive n hn hm c hc,?_,?_⟩
  · have E:=odd_tilt_moment c (∅:Finset J)
    have N(i:J):omitSet i≠∅:=nonempty_iff_ne_empty.mp (omit_set_nonempty i (by omega))
    simp [walsh,N] at E
    exact E
  · intro S hs
    have H:=(low_family_membership k S).mp hs
    rw [odd_tilt_moment]
    have N(i:J):omitSet i≠S:=by
      intro E
      have G:=congrArg Finset.card E
      rw [omit_set_card,hn] at G
      omega
    simp [H.1.ne_empty,N]
theorem odd_tilt_payoff (r d c:ℝ) (i:J):
    (∑ x:J→Bool,oddTilt c x*factScore r d x)=
      iidSlice (J:=J) r d+c*(Fintype.card J:ℝ)*walshCoeff (factScore r d) (omitSet i):=by
  unfold oddTilt omitSum
  calc
    _=∑ x:J→Bool,(uniformFacts x*factScore r d x+c*(∑ j:J,uniformFacts x*factScore r d x*walsh (omitSet j) x)):=by
      apply sum_congr rfl;intro x _
      unfold omitChar omitSet
      rw [←mul_sum];ring
    _=_:=by
      rw [sum_add_distrib,←mul_sum,sum_comm]
      simp_rw [←coeff_uniform_expect,omit_coeff_symmetric r d _ i,sum_const,card_univ,nsmul_eq_mul]
      have E:=coeff_uniform_expect (factScore (J:=J) r d) ∅
      simp only [walsh,prod_empty,mul_one,fact_score_constant_coeff] at E
      rw [←E];ring
#print axioms omit_coeff_symmetric
#print axioms odd_tilt_moment
#print axioms odd_tilt_positive
#print axioms odd_tilt_low_moments
#print axioms odd_tilt_payoff
end
end DecisionDispatch
