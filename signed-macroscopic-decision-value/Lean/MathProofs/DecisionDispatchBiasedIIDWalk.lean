import MathProofs.DecisionDispatchBiasedNormalized
import MathProofs.DecisionDispatchBiasedIIDMass
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
def biasedIIDMixed (p:ℝ) (n r j:ℕ):ℝ:=
    ∑ x:Fin n→Bool,biasedIIDMass p x*(biasedNormalizedFact p x)^r*biasedNormalizedMonic p j x
theorem biased_iid_mixed_walk (p:ℝ) (hp:0<p) (hp1:p<1) (n:ℕ) (hn:0<n) (r j:ℕ):
    biasedIIDMixed p n r j=diagonalBackwardWalk (n+1) (normalizedKrawWeight n) (biasedDiagonal p n) r j:=by
  induction r generalizing j with
  | zero=>
    unfold biasedIIDMixed
    simp only [pow_zero,mul_one,diagonalBackwardWalk]
    exact biased_normalized_expect p (biasedIIDMass p) id j j (biased_iid_mass_sum p) (biased_iid_moments p j) le_rfl
  | succ r ih=>
    by_cases jn:j≤n
    · rw [diagonalBackwardWalk,if_pos (by omega : j<n+1)]
      unfold biasedIIDMixed
      calc
        _=∑ x:Fin n→Bool,biasedIIDMass p x*(biasedNormalizedFact p x)^r*
          ((if j=0 then 0 else normalizedKrawWeight n j*biasedNormalizedMonic p (j-1) x)+
           biasedDiagonal p n j*biasedNormalizedMonic p j x+biasedNormalizedMonic p (j+1) x):=by
          apply sum_congr rfl;intro x _
          rw [←biased_normalized_recurrence p hp hp1 hn j jn x,pow_succ]
          ring
        _=(if j=0 then 0 else normalizedKrawWeight n j*biasedIIDMixed p n r (j-1))+
           biasedDiagonal p n j*biasedIIDMixed p n r j+biasedIIDMixed p n r (j+1):=by
          by_cases hz:j=0
          · simp only [if_pos hz,zero_add,biasedIIDMixed,mul_add,sum_add_distrib,mul_sum]
            congr 1
            apply sum_congr rfl;intro x _;ring
          · simp only [if_neg hz,biasedIIDMixed,mul_add,sum_add_distrib,mul_sum]
            congr 1
            congr 1
            · apply sum_congr rfl;intro x _;ring
            · apply sum_congr rfl;intro x _;ring
        _=_:=by rw [ih,ih,ih]
    · rw [diagonalBackwardWalk,if_neg (by omega : ¬ j<n+1)]
      unfold biasedIIDMixed
      simp_rw [biased_normalized_outside p j _ (by omega : n<j),mul_zero,sum_const_zero]
theorem biased_iid_return (p:ℝ) (hp:0<p) (hp1:p<1) (n r:ℕ) (hn:0<n):
    (∑ x:Fin n→Bool,biasedIIDMass p x*(biasedNormalizedFact p x)^r)=
      diagonalBackwardWalk (n+1) (normalizedKrawWeight n) (biasedDiagonal p n) r 0:=by
  rw [←biased_iid_mixed_walk p hp hp1 n hn r 0]
  simp [biasedIIDMixed,biased_normalized_zero]
theorem biased_diagonal_tendsto (p:ℝ) (hp:0<p) (hp1:p<1) (j:ℕ):
    Tendsto (fun n:ℕ=>biasedDiagonal p n j) atTop (𝓝 0):=by
  have V:0<p*(1-p):=mul_pos hp (sub_pos.mpr hp1)
  have S:=Real.continuous_sqrt.continuousAt.tendsto.comp nat_real_inv_zero
  rw [Real.sqrt_zero] at S
  change Tendsto (fun n:ℕ=>Real.sqrt (1/(n:ℝ))) atTop (𝓝 0) at S
  have H:=S.const_mul ((1-2*p)*(j:ℝ)/Real.sqrt (p*(1-p)))
  simp only [mul_zero] at H
  apply H.congr
  intro n
  unfold biasedDiagonal biasedScale
  change (1-2*p)*(j:ℝ)/Real.sqrt (p*(1-p))*Real.sqrt (1/(n:ℝ))=_
  rw [Real.sqrt_mul (by positivity : 0≤(n:ℝ)),one_div,Real.sqrt_inv]
  ring
theorem biased_iid_normalized_limit (p:ℝ) (hp:0<p) (hp1:p<1) (r m:ℕ) (hm:0 < m) (hr:r < 2*m):
    Tendsto (fun n:ℕ=>∑ x:Fin n→Bool,biasedIIDMass p x*(biasedNormalizedFact p x)^r)
      atTop (𝓝 (hermiteWalk m r 0:ℝ)):=by
  apply (diagonal_growing_return_limit (biasedDiagonal p) (biased_diagonal_tendsto p hp hp1) r m hm hr).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (biased_iid_return p hp hp1 n r hn).symm
theorem biased_iid_signed_limit (p:ℝ) (hp:0<p) (hp1:p<1) (r m:ℕ) (hm:0 < m) (hr:r < 2*m):
    Tendsto (fun n:ℕ=>∑ x:Fin n→Bool,biasedIIDMass p x*(centeredSum p x/Real.sqrt (n:ℝ))^r)
      atTop (𝓝 ((Real.sqrt (p*(1-p)))^r*(hermiteWalk m r 0:ℝ))) :=by
  have V:0<p*(1-p):=mul_pos hp (sub_pos.mpr hp1)
  have H:=(biased_iid_normalized_limit p hp hp1 r m hm hr).const_mul ((Real.sqrt (p*(1-p)))^r)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [mul_sum]
  apply sum_congr rfl;intro x _
  rw [show Real.sqrt (p*(1-p))^r*(biasedIIDMass p x*biasedNormalizedFact p x^r)=biasedIIDMass p x*(Real.sqrt (p*(1-p))*biasedNormalizedFact p x)^r by rw [mul_pow];ring]
  unfold biasedNormalizedFact biasedScale
  rw [Real.sqrt_mul (by positivity : 0≤(n:ℝ))]
  have R:Real.sqrt (p*(1-p))≠0:=ne_of_gt (Real.sqrt_pos.2 V)
  have N:Real.sqrt (n:ℝ)≠0:=ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hn))
  have E:Real.sqrt (p*(1-p))*(centeredSum p x/(Real.sqrt (n:ℝ)*Real.sqrt (p*(1-p))))=centeredSum p x/Real.sqrt (n:ℝ):=by
    generalize Real.sqrt (p*(1-p))=a at *
    generalize Real.sqrt (n:ℝ)=b at *
    field_simp [N,R];ring
  rw [E]
#print axioms biased_iid_mixed_walk
#print axioms biased_iid_return
#print axioms biased_diagonal_tendsto
#print axioms biased_iid_normalized_limit
#print axioms biased_iid_signed_limit
end
end DecisionDispatch
