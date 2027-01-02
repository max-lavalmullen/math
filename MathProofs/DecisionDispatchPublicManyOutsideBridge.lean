import MathProofs.DecisionDispatchPublicManyOutside
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {P J Ω:Type} [Fintype P] [DecidableEq P] [Fintype J] [Fintype Ω]
theorem public_many_remainder_obedient (p:ℝ) (hp:0<p) (hp1:p<1) (n k:ℕ) (hn:0<n) (hk:2≤k)
    (μ:(P→Bool)→Ω→ℝ) (F:(P→Bool)→Ω→Fin n→Bool)
    (mn:∀ b i,0≤μ b i) (ms:∀ b,∑ i,μ b i=1)
    (M:biasedMarginal p (publicManyMass p μ) (publicManyFact F) k)
    (w:(P→Bool)→J→Ω→ℝ) (wn:∀ b j i,0≤w b j i)
    (row:∀ b i,∑ j,w b j i≤μ b i)
    (a:(P→Bool)→ℝ) (ap:∀ b,0<a b)
    (small:∀ b,(∑ j,∑ i,w b j i)≤1/2)
    (size:∀ b,p*(1-p)/(n:ℝ)<publicManyProb p b*(a b)^2/2):
    ∀ b,let r:=fun i=>μ b i-∑ j,w b j i
      (0<∑ i,r i)∧|(∑ i,r i*centeredFraction p (F b i))/(∑ i,r i)|<a b:=by
  intro b
  let r(i:Ω):ℝ:=μ b i-∑ j,w b j i
  have rn:∀ i,0≤r i:=fun i=>sub_nonneg.mpr (row b i)
  have rm:∀ i,r i≤μ b i:=fun i=>sub_le_self _ (sum_nonneg fun j _=>wn b j i)
  have R:(1/2:ℝ)≤∑ i,r i:=by unfold r;rw [sum_sub_distrib,ms,sum_comm];linarith [small b]
  have P2:=public_many_pool_second p hp hp1 n k hn hk μ F mn ms M
  have pp:0<publicManyProb p b:=public_many_prob_pos p hp hp1 b
  have L:publicManyProb p b*(∑ i,μ b i*(centeredFraction p (F b i))^2)≤p*(1-p)/(n:ℝ):=by
    rw [←P2]
    exact single_le_sum (f:=fun z:P→Bool=>publicManyProb p z*(∑ i:Ω,μ z i*(centeredFraction p (F z i))^2))
      (fun z _=>mul_nonneg (public_many_prob_pos p hp hp1 z).le
        (sum_nonneg fun i _=>mul_nonneg (mn z i) (sq_nonneg (centeredFraction p (F z i))))) (mem_univ b)
  have U:∑ i,μ b i*(centeredFraction p (F b i))^2<(a b)^2/2:=by
    by_contra! h
    have H:=mul_le_mul_of_nonneg_left h pp.le
    have Z:=L.trans_lt (size b)
    have E:publicManyProb p b*((a b)^2/2)=publicManyProb p b*(a b)^2/2:=by ring
    rw [E] at H
    exact (not_lt_of_ge H) Z
  have Q:∑ i,r i*(centeredFraction p (F b i))^2<(a b)^2*(∑ i,r i):=by
    have T:(∑ i:Ω,r i*(centeredFraction p (F b i))^2)≤∑ i:Ω,μ b i*(centeredFraction p (F b i))^2:=
      sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (rm i) (sq_nonneg (centeredFraction p (F b i))))
    have V:=mul_le_mul_of_nonneg_left R (sq_nonneg (a b))
    exact T.trans_lt (U.trans_le (by linarith [V]))
  exact ⟨by linarith,remainder_mean_strict r (fun i=>centeredFraction p (F b i)) rn (by linarith) (a b) (ap b) Q⟩
#print axioms public_many_remainder_obedient
end
end DecisionDispatch
