import MathProofs.DecisionDispatchPublicManyConverse
import MathProofs.DecisionDispatchPublicBitUpper
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
variable {P:Type} [Fintype P] [DecidableEq P]
def publicManyPrice (γ:P×Bool→ℝ) (z:P→Bool):ℝ:=∑ i,γ (i,z i)
theorem public_many_sum_price (γ:P×Bool→ℝ) (z:P→Bool) (a:ℝ):
    a*publicManyPrice γ z=∑ u:P×Bool,if z u.1=u.2 then a*γ u else 0:=by
  unfold publicManyPrice;rw [Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl;intro i _
  cases h:z i <;> simp [h,Fintype.sum_bool]
theorem public_many_cutoff_split (s:ℕ) (c C D:ℝ) (γ:P×Bool→ℝ) (z:P→Bool) (x:ℝ):
    publicBitCutoff s c (C+publicManyPrice γ z) D x=
      publicBitCutoff s c C D x+
      ∑ u:P×Bool,if z u.1=u.2 then publicBitCutoff s c (γ u) 0 x else 0:=by
  unfold publicBitCutoff
  by_cases h:|x|<c
  · simp [h]
  · simp only [if_neg h,zero_mul,add_zero]
    rw [show (C+publicManyPrice γ z+D*x)*x^(2*(s+1))=(C+D*x)*x^(2*(s+1))+x^(2*(s+1))*publicManyPrice γ z by ring,public_many_sum_price]
    congr 1;apply sum_congr rfl;intro u _;split <;> ring
/-- Shared signed price and nonnegative prices for individual public-bit
margins. Each marginal applies to a mixture of full public histories. -/
theorem public_many_weighted_upper (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ)
    (c C D ε:ℝ) (γ:P×Bool→ℝ) (hc:0<c) (he:0<ε)
    (H:∀ x,-p≤x→x≤1-p→0≤C+D*x) (gn:∀ u,0≤γ u):
    ∀ᶠ n:ℕ in atTop,∀ (Ω:Type) [Fintype Ω]
      (μ:(P→Bool)→Ω→ℝ) (F:(P→Bool)→Ω→Fin n→Bool)
      (mn:∀ b i,0≤μ b i) (ms:∀ b,∑ i,μ b i=1)
      (M:biasedMarginal p (publicManyMass p μ) (publicManyFact F) (2*(s+1)+1)),
      (n:ℝ)^(s+1)*(∑ z,publicManyProb p z*(∑ i,μ z i*
        publicBitCutoff s c (C+publicManyPrice γ z) D (centeredFraction p (F z i))))≤
      (C+∑ u:P×Bool,bernProb p u.2*γ u)*((s+1).factorial:ℝ)*(p*(1-p))^(s+1)+
        (1+(Fintype.card (P×Bool):ℝ))*ε:=by
  have Q:=biased_affine_eventual_upper p hp hp1 s (2*(s+1)+1) true (by simp)
    (publicBitCutoff s c C D) c C D ε hc he (by simp) H
    (fun x h=>by simp [publicBitCutoff,h]) (fun x _ _ h=>by simp [publicBitCutoff,not_lt.mpr h])
  have G:∀ᶠ n:ℕ in atTop,∀ u:P×Bool,∀ (Ω:Type) [Fintype Ω]
      (μ:Ω→ℝ) (F:Ω→Fin n→Bool) (mn:∀ i,0≤μ i) (ms:∑ i,μ i=1)
      (M:biasedMarginal p μ F (2*(s+1))),
      (n:ℝ)^(s+1)*(∑ i,μ i*publicBitCutoff s c (γ u) 0 (centeredFraction p (F i)))≤
        γ u*((s+1).factorial:ℝ)*(p*(1-p))^(s+1)+ε:=by
    apply Filter.eventually_all.mpr;intro u
    apply biased_affine_eventual_upper p hp hp1 s (2*(s+1)) false (by simp)
      (publicBitCutoff s c (γ u) 0) c (γ u) 0 ε hc he (by simp)
    · intro x _ _;simpa using gn u
    · intro x h;simp [publicBitCutoff,h]
    · intro x _ _ h;simp [publicBitCutoff,not_lt.mpr h]
  filter_upwards [Q,G] with n U V
  intro Ω _ μ F mn ms M
  let π:=publicManyProb (P:=P) p
  let Z:=(P→Bool)×Ω
  let f(v:Z):=F v.1 v.2
  let ν:=publicManyMass p μ
  have pn(z:P→Bool):0≤π z:=(public_many_prob_pos p hp hp1 z).le
  have pp(b:Bool):0<bernProb p b:=by cases b <;> simp [bernProb,hp,sub_pos.mpr hp1]
  have pu(b:Bool):bernProb p b≤1:=by cases b <;> simp [bernProb,hp.le,hp1.le]
  have mass:∑ v:Z,ν v=1:=by
    rw [Fintype.sum_prod_type]
    simp_rw [ν,publicManyMass,←mul_sum,ms,mul_one]
    exact public_many_prior_sum p
  have M0:=public_many_marginal_pool p _ μ F M
  have A:=U Z ν f (fun v=>mul_nonneg (pn v.1) (mn v.1 v.2)) mass M0
  let νu(u:P×Bool):Z→ℝ:=publicManyConditionalMass p μ u.1 u.2
  have Mu(u:P×Bool):biasedMarginal p (νu u) f (2*(s+1)):=
    public_many_marginal_coordinate p hp hp1 _ u.1 u.2 μ F M
  have N(u:P×Bool)(v:Z):0≤νu u v:=by
    unfold νu publicManyConditionalMass;split
    · exact div_nonneg (mul_nonneg (pn v.1) (mn v.1 v.2)) (pp u.2).le
    · exact le_rfl
  have S(u:P×Bool):∑ v:Z,νu u v=1:=by simpa [marginalMatch] using Mu u ∅ (by simp) (fun _=>false)
  have R(u:P×Bool):=mul_le_mul_of_nonneg_left (V u Z (νu u) f (N u) (S u) (Mu u)) (pp u.2).le
  have E(u:P×Bool)(v:Z):bernProb p u.2*νu u v=if v.1 u.1=u.2 then ν v else 0:=by
    unfold νu publicManyConditionalMass;split <;> simp [ν] <;> field_simp [(pp u.2).ne']
  let B:ℝ:=((s+1).factorial:ℝ)*(p*(1-p))^(s+1)
  let h(u:P×Bool)(v:Z):ℝ:=publicBitCutoff s c (γ u) 0 (centeredFraction p (f v))
  have RR(u:P×Bool):(n:ℝ)^(s+1)*(∑ v:Z,ν v*(if v.1 u.1=u.2 then h u v else 0))≤
      bernProb p u.2*γ u*B+ε:=by
    have e:bernProb p u.2*((n:ℝ)^(s+1)*(∑ v:Z,νu u v*h u v))=
      (n:ℝ)^(s+1)*(∑ v:Z,ν v*(if v.1 u.1=u.2 then h u v else 0)):=by
      rw [←mul_assoc,mul_comm (bernProb p u.2),mul_assoc,mul_sum]
      congr 1;apply sum_congr rfl;intro v _
      rw [←mul_assoc,E];by_cases K:v.1 u.1=u.2 <;> simp [K]
    have T:bernProb p u.2*((n:ℝ)^(s+1)*(∑ v:Z,νu u v*h u v))≤bernProb p u.2*(γ u*B+ε):=by
      simpa only [B,h,mul_assoc] using R u
    rw [e] at T
    nlinarith [mul_le_mul_of_nonneg_right (pu u.2) he.le]
  have T:=sum_le_sum (s:=univ) (fun u (_:u∈(univ:Finset (P×Bool)))=>RR u)
  have L:(n:ℝ)^(s+1)*(∑ z,π z*(∑ i,μ z i*
        publicBitCutoff s c (C+publicManyPrice γ z) D (centeredFraction p (F z i))))=
      (n:ℝ)^(s+1)*(∑ v:Z,ν v*publicBitCutoff s c C D (centeredFraction p (f v)))+
      ∑ u:P×Bool,(n:ℝ)^(s+1)*(∑ v:Z,ν v*(if v.1 u.1=u.2 then h u v else 0)):=by
    have E0:(∑ z,π z*(∑ i,μ z i*publicBitCutoff s c (C+publicManyPrice γ z) D (centeredFraction p (F z i))))=
      ∑ v:Z,ν v*publicBitCutoff s c (C+publicManyPrice γ v.1) D (centeredFraction p (f v)):=by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl;intro z _;rw [mul_sum];apply sum_congr rfl;intro i _
      unfold ν publicManyMass π f;ring
    rw [E0]
    simp_rw [public_many_cutoff_split]
    change (n:ℝ)^(s+1)*(∑ v:Z,ν v*(publicBitCutoff s c C D (centeredFraction p (f v))+∑ u:P×Bool,if v.1 u.1=u.2 then h u v else 0))=_
    simp_rw [mul_add,sum_add_distrib]
    rw [mul_add]
    congr 1
    have K:(∑ v:Z,ν v*(∑ u:P×Bool,if v.1 u.1=u.2 then h u v else 0))=
      ∑ u:P×Bool,∑ v:Z,ν v*(if v.1 u.1=u.2 then h u v else 0):=by
      simp_rw [mul_sum];rw [sum_comm]
    rw [K,mul_sum]
  change (n:ℝ)^(s+1)*(∑ z,π z*(∑ i,μ z i*
        publicBitCutoff s c (C+publicManyPrice γ z) D (centeredFraction p (F z i))))≤_
  rw [L]
  have TT:(∑ u:P×Bool,(bernProb p u.2*γ u*B+ε))=
      (∑ u:P×Bool,bernProb p u.2*γ u)*B+(Fintype.card (P×Bool):ℝ)*ε:=by
    rw [sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul,card_univ]
  rw [TT] at T
  have AA:(n:ℝ)^(s+1)*(∑ v:Z,ν v*publicBitCutoff s c C D (centeredFraction p (f v)))≤C*B+ε:=by
    simpa only [B,mul_assoc] using A
  have G:((C+∑ u:P×Bool,bernProb p u.2*γ u)*((s+1).factorial:ℝ)*(p*(1-p))^(s+1))=(C+∑ u:P×Bool,bernProb p u.2*γ u)*B:=by unfold B;ring
  rw [G]
  nlinarith
#print axioms public_many_sum_price
#print axioms public_many_cutoff_split
#print axioms public_many_weighted_upper
end
end DecisionDispatch
