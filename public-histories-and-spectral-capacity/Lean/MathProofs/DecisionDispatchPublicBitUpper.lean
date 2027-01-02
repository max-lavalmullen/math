import MathProofs.DecisionDispatchPublicBitConverse
import MathProofs.DecisionDispatchBiasedEventualUpper
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
def publicBitCutoff (s:ℕ) (c C D x:ℝ):ℝ:=
  if |x|<c then 0 else (C+D*x)*x^(2*(s+1))
theorem public_bit_cutoff_add (s:ℕ) (c C D γ x:ℝ):
    publicBitCutoff s c (C+γ) D x=
      publicBitCutoff s c C D x+publicBitCutoff s c γ 0 x:=by
  unfold publicBitCutoff
  split <;> ring
/-- Common signed price for the pooled moment plus independent nonnegative
branch shadow prices. This is uniform in all operational probability laws. -/
theorem public_bit_weighted_upper (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ)
    (c C D ε:ℝ) (γ:Bool→ℝ) (hc:0<c) (he:0<ε)
    (H:∀ x,-p≤x→x≤1-p→0≤C+D*x) (gn:∀ b,0≤γ b):
    ∀ᶠ n:ℕ in atTop,∀ (Ω:Type) [Fintype Ω]
      (μ:Bool→Ω→ℝ) (F:Bool→Ω→Fin n→Bool)
      (mn:∀ b i,0≤μ b i) (ms:∀ b,∑ i,μ b i=1)
      (M:biasedMarginal p (publicBitMass p μ) (publicBitFact F) (2*(s+1)+1)),
      (n:ℝ)^(s+1)*(∑ b:Bool,bernProb p b*(∑ i,μ b i*
        publicBitCutoff s c (C+γ b) D (centeredFraction p (F b i))))≤
      (C+∑ b:Bool,bernProb p b*γ b)*((s+1).factorial:ℝ)*(p*(1-p))^(s+1)+2*ε:=by
  have P:=biased_affine_eventual_upper p hp hp1 s (2*(s+1)+1) true (by simp)
    (publicBitCutoff s c C D) c C D ε hc he (by simp) H
    (fun x h=>by simp [publicBitCutoff,h])
    (fun x _ _ h=>by simp [publicBitCutoff,not_lt.mpr h])
  have G:∀ᶠ n:ℕ in atTop,∀ b:Bool,∀ (Ω:Type) [Fintype Ω]
      (μ:Ω→ℝ) (F:Ω→Fin n→Bool) (mn:∀ i,0≤μ i) (ms:∑ i,μ i=1)
      (M:biasedMarginal p μ F (2*(s+1))),
      (n:ℝ)^(s+1)*(∑ i,μ i*publicBitCutoff s c (γ b) 0 (centeredFraction p (F i)))≤
        γ b*((s+1).factorial:ℝ)*(p*(1-p))^(s+1)+ε:=by
    apply Filter.eventually_all.mpr
    intro b
    apply biased_affine_eventual_upper p hp hp1 s (2*(s+1)) false (by simp)
      (publicBitCutoff s c (γ b) 0) c (γ b) 0 ε hc he (by simp)
    · intro x _ _;simpa using gn b
    · intro x h;simp [publicBitCutoff,h]
    · intro x _ _ h;simp [publicBitCutoff,not_lt.mpr h]
  filter_upwards [P,G] with n U V
  intro Ω _ μ F mn ms M
  have pb(b:Bool):0≤bernProb p b:=by cases b <;> simp [bernProb,hp.le,sub_nonneg.mpr hp1.le]
  have mass:∑ v:Bool×Ω,publicBitMass p μ v=1:=by
    rw [Fintype.sum_prod_type]
    simp_rw [publicBitMass,←mul_sum,ms,mul_one]
    simp [bernProb]
  have Q:=U (Bool×Ω) (publicBitMass p μ) (fun v=>F v.1 v.2)
    (fun v=>mul_nonneg (pb v.1) (mn v.1 v.2)) mass
    (public_bit_marginal_pool p _ μ F M)
  have R(b:Bool):=V b Ω (μ b) (F b) (mn b) (ms b)
    (by simpa using public_bit_marginal_branch p hp hp1 _ (by omega) μ F M b)
  have X:(∑ v:Bool×Ω,publicBitMass p μ v*publicBitCutoff s c C D (centeredFraction p (F v.1 v.2)))=
      ∑ b:Bool,bernProb p b*(∑ i,μ b i*publicBitCutoff s c C D (centeredFraction p (F b i))):=by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl;intro b _
    rw [mul_sum];apply sum_congr rfl;intro i _
    unfold publicBitMass;ring
  rw [X] at Q
  have R2:=sum_le_sum (s:=univ) (fun b (_:b∈(univ:Finset Bool))=>mul_le_mul_of_nonneg_left (R b) (pb b))
  simp_rw [public_bit_cutoff_add,mul_add,sum_add_distrib] 
  have EQ:(n:ℝ)^(s+1)*(∑ b:Bool,bernProb p b*(∑ i,μ b i*publicBitCutoff s c C D (centeredFraction p (F b i))))+
       (∑ b:Bool,bernProb p b*((n:ℝ)^(s+1)*(∑ i,μ b i*publicBitCutoff s c (γ b) 0 (centeredFraction p (F b i)))))=
       (n:ℝ)^(s+1)*((∑ b:Bool,bernProb p b*(∑ i,μ b i*publicBitCutoff s c C D (centeredFraction p (F b i))))+
       (∑ b:Bool,bernProb p b*(∑ i,μ b i*publicBitCutoff s c (γ b) 0 (centeredFraction p (F b i))))):=by
    rw [mul_add];congr 1
    rw [mul_sum];apply sum_congr rfl;intro b _;ring
  simp_rw [mul_add,sum_add_distrib]
  rw [←EQ]
  rw [Fintype.sum_bool] at R2 Q ⊢
  simp [bernProb] at R2 Q ⊢
  linarith [R2,Q]
#print axioms public_bit_cutoff_add
#print axioms public_bit_weighted_upper
end
end DecisionDispatch
