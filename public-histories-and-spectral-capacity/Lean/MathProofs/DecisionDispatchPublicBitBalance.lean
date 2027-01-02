import MathProofs.DecisionDispatchPublicBitTail
namespace DecisionDispatch
open Finset
noncomputable section
variable {K:Type} [Fintype K]
/-- A shared compensating spectral cost can be placed in any branch. The
capacity allocation is proportional to the unused branch quotas. -/
theorem public_bit_spare_capacity (π A:K→ℝ) (B R:ℝ)
    (πn:∀ b,0≤π b) (πs:∑ b,π b=1)
    (An:∀ b,A b<B) (Rn:0≤R) (H:(∑ b,π b*A b)+R<B):
    ∃ r:K→ℝ,(∀ b,0≤r b ∧ A b+r b<B) ∧ ∑ b,π b*r b=R:=by
  let L:=B-∑ b,π b*A b
  have Lp:0<L:=by dsimp [L];linarith
  have RL:R<L:=by dsimp [L];linarith
  let r(b:K):=(B-A b)*(R/L)
  refine ⟨r,fun b=>⟨mul_nonneg (sub_nonneg.mpr (An b).le) (div_nonneg Rn Lp.le),?_⟩,?_⟩
  · have H1:R/L<1:=(div_lt_one Lp).mpr RL
    have T:=mul_lt_mul_of_pos_left H1 (sub_pos.mpr (An b))
    dsimp [r];rw [mul_one] at T;linarith
  · calc
      _=(∑ b,π b*(B-A b))*(R/L):=by rw [sum_mul];apply sum_congr rfl;intro b _;dsimp [r];ring
      _=L*(R/L):=by
        congr 1
        simp_rw [mul_sub,sum_sub_distrib,←sum_mul,πs,one_mul]
        rfl
      _=R:=by field_simp
/-- The exact minimum cost of balancing pooled signed moment H at the
opposite endpoint. No extra branch restrictions beyond spare capacity. -/
theorem public_bit_endpoint_cost (p:ℝ) (hp:0<p) (hp1:p<1)
    (H:ℝ):
    ∃ t R:ℝ,-p≤t ∧ t≤1-p ∧ t≠0 ∧ 0≤R ∧
      R=max (H/p) (-H/(1-p)) ∧ R*t=-H:=by
  by_cases h:0≤H
  · refine ⟨-p,H/p,le_rfl,by linarith,neg_ne_zero.mpr hp.ne',div_nonneg h hp.le,?_,?_⟩
    · rw [max_eq_left]
      exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans (div_nonneg h hp.le)
    · field_simp [hp.ne',(sub_pos.mpr hp1).ne']
  · have h':H≤0:=le_of_not_ge h
    refine ⟨1-p,-H/(1-p),by linarith,le_rfl,(sub_pos.mpr hp1).ne',
      div_nonneg (by linarith) (sub_nonneg.mpr hp1.le),?_,?_⟩
    · rw [max_eq_right]
      exact (div_nonpos_of_nonpos_of_nonneg h' hp.le).trans (div_nonneg (by linarith) (sub_nonneg.mpr hp1.le))
    · field_simp [hp.ne',(sub_pos.mpr hp1).ne']
theorem public_bit_balanced_capacity (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ)
    (π A H:K→ℝ) (B:ℝ)
    (πn:∀ b,0≤π b) (πs:∑ b,π b=1)
    (An:∀ b,A b<B)
    (cap:(∑ b,π b*A b)+max ((∑ b,π b*H b)/p) (-(∑ b,π b*H b)/(1-p))<B):
    ∃ t:ℝ,∃ w:K→ℝ,-p≤t ∧ t≤1-p ∧ (∀ b,0≤w b ∧ A b+w b*t^(2*s)<B) ∧
      ∑ b,π b*(H b+w b*t^(2*s+1))=0:=by
  let H0:=∑ b,π b*H b
  obtain ⟨t,R,tl,tu,tn,Rn,RE,RT⟩:=public_bit_endpoint_cost p hp hp1 H0
  have C:(∑ b,π b*A b)+R<B:=by rw [RE];exact cap
  obtain ⟨r,rn,rs⟩:=public_bit_spare_capacity π A B R πn πs An Rn C
  let w(b:K):=r b/t^(2*s)
  have P:0<t^(2*s):=by rw [pow_mul];exact pow_pos (sq_pos_of_ne_zero tn) _
  have E(b:K):w b*t^(2*s)=r b:=div_mul_cancel₀ _ P.ne'
  refine ⟨t,w,tl,tu,fun b=>⟨div_nonneg (rn b).1 P.le,by rw [E];exact (rn b).2⟩,?_⟩
  simp_rw [pow_succ,←mul_assoc,E,mul_add,sum_add_distrib]
  have T:(∑ b,π b*(r b*t))=R*t:=by
    rw [←rs,sum_mul];apply sum_congr rfl;intro b _;ring
  rw [T,RT]
  exact add_neg_cancel _
/-- Necessary aggregate constraint for every completion, including
arbitrarily many unselected atoms in different branches. -/
theorem public_bit_balance_necessary {I:Type} [Fintype I] (p:ℝ) (hp:0<p) (hp1:p<1)
    (π A H:K→ℝ) (B:ℝ) (w t:K→I→ℝ)
    (πn:∀ b,0≤π b) (πs:∑ b,π b=1)
    (wn:∀ b i,0≤w b i) (tl:∀ b i,-p≤t b i) (tu:∀ b i,t b i≤1-p)
    (cap:∀ b,A b+∑ i,w b i≤B)
    (bal:(∑ b,π b*(H b+∑ i,w b i*t b i))=0):
    (∑ b,π b*A b)+max ((∑ b,π b*H b)/p) (-(∑ b,π b*H b)/(1-p))≤B:=by
  let R:=∑ b,π b*(∑ i,w b i)
  let T:=∑ b,π b*(∑ i,w b i*t b i)
  let H0:=∑ b,π b*H b
  have Hbal:H0+T=0:=by
    simpa [H0,T,mul_add,sum_add_distrib] using bal
  have C:(∑ b,π b*A b)+R≤B:=by
    have V:=sum_le_sum (s:=univ) (fun b (_:b∈(univ:Finset K))=>mul_le_mul_of_nonneg_left (cap b) (πn b))
    simpa [R,mul_add,sum_add_distrib,←sum_mul,πs] using V
  have L: -p*R≤T:=by
    unfold R T
    rw [mul_sum]
    apply sum_le_sum;intro b _
    rw [show -p*(π b*(∑ i,w b i))=π b*((-p)*(∑ i,w b i)) by ring]
    apply mul_le_mul_of_nonneg_left _ (πn b)
    rw [mul_sum]
    apply sum_le_sum;intro i _
    rw [mul_comm (-p)]
    exact mul_le_mul_of_nonneg_left (tl b i) (wn b i)
  have U:T≤(1-p)*R:=by
    unfold R T
    rw [mul_sum]
    apply sum_le_sum;intro b _
    rw [show (1-p)*(π b*(∑ i,w b i))=π b*((1-p)*(∑ i,w b i)) by ring]
    apply mul_le_mul_of_nonneg_left _ (πn b)
    rw [mul_sum]
    apply sum_le_sum;intro i _
    rw [mul_comm (1-p)]
    exact mul_le_mul_of_nonneg_left (tu b i) (wn b i)
  have L1:H0/p≤R:=(div_le_iff₀ hp).mpr (by linarith)
  have U1:-H0/(1-p)≤R:=(div_le_iff₀ (sub_pos.mpr hp1)).mpr (by linarith)
  exact (add_le_add_left (max_le L1 U1) _).trans C
#print axioms public_bit_balance_necessary
#print axioms public_bit_spare_capacity
#print axioms public_bit_endpoint_cost
#print axioms public_bit_balanced_capacity
end
end DecisionDispatch
