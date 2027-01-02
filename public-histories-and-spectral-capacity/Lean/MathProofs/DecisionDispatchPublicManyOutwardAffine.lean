import MathProofs.DecisionDispatchPublicManyUpper
import MathProofs.DecisionDispatchPersuasionLimit
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {P J:Type} [Fintype P] [DecidableEq P] [Fintype J]
theorem public_many_outward_affine_upper (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ)
    (C D:ℝ) (γ:P×Bool→ℝ)
    (H:∀ x,-p≤x→x≤1-p→0≤C+D*x) (gn:∀ b,0≤γ b)
    (A L mass y:(P→Bool)×J→ℝ) (bn:∀ u,0 ≤ mass u)
    (dom:∀ u x,-p≤x→x≤1-p→A u*x+L u≤(C+publicManyPrice γ u.1+D*x)*x^(2*(s+1)))
    (Ω:ℕ→Type) [∀ n,Fintype (Ω n)]
    (μ:∀ n,(P→Bool)→Ω n→ℝ) (F:∀ n,(P→Bool)→Ω n→Fin n→Bool)
    (w:∀ n,(P→Bool)→J→Ω n→ℝ) (q:ℕ→(P→Bool)×J→ℝ)
    (valid:∀ᶠ n:ℕ in atTop,
      (∀ b i,0≤μ n b i)∧(∀ b,∑ i,μ n b i=1)∧
      biasedMarginal p (publicManyMass p (μ n)) (publicManyFact (F n)) (2*(s+1)+1)∧
      (∀ b j i,0≤w n b j i)∧(∀ b i,∑ j,w n b j i≤μ n b i)∧
      (∀ b j,q n (b,j)*(∑ i,w n b j i)=∑ i,w n b j i*centeredFraction p (F n b i)))
    (bm:∀ u,Tendsto (fun n:ℕ=>(n:ℝ)^(s+1)*publicManyProb p u.1*(∑ i,w n u.1 u.2 i)) atTop (𝓝 (mass u)))
    (mono:∀ᶠ n:ℕ in atTop,∀ u,A u*y u+L u≤A u*q n u+L u):
    (∑ u,mass u*(A u*y u+L u))≤
      (C+∑ u:P×Bool,bernProb p u.2*γ u)*((s+1).factorial:ℝ)*(p*(1-p))^(s+1):=by
  have L0:∀ u,L u≤0:=by
    intro u
    have X:=dom u 0 (by linarith) (by linarith)
    rw [zero_pow (by omega),mul_zero,mul_zero,zero_add] at X
    exact X
  apply persuasion_limit_price mass y A L (fun n u=>(n:ℝ)^(s+1)*publicManyProb p u.1*(∑ i,w n u.1 u.2 i)) (fun _=>y) _ (1+(Fintype.card (P×Bool):ℝ)) bn (by positivity) bm (fun _=>tendsto_const_nhds)
  intro δ ε dp ep
  obtain ⟨c,cp,small⟩:=persuasion_affine_small A L L0 δ dp
  filter_upwards [valid,mono,public_many_weighted_upper p hp hp1 s c C D ε γ cp ep H gn,
    eventually_gt_atTop (0:ℕ)] with n V Mono U hn
  obtain ⟨mn,ms,M,wn,row,mean⟩:=V
  have B(b:P→Bool)(i:Ω n): -p≤centeredFraction p (F n b i) ∧ centeredFraction p (F n b i)≤1-p:=
    centered_fraction_bounds p (F n b i) (by simpa using hn)
  let f(b:P→Bool):=publicBitCutoff s c (C+publicManyPrice γ b) D
  have N(b:P→Bool)(i:Ω n):0≤f b (centeredFraction p (F n b i)):=by
    unfold f publicBitCutoff
    split
    · exact le_rfl
    · apply mul_nonneg
      · linarith [H _ (B b i).1 (B b i).2,(show 0≤publicManyPrice γ b from sum_nonneg (s:=univ) (fun (i:P) _=>gn (i,b i)))]
      · rw [pow_mul];positivity
  have HP(b:P→Bool)(j:J)(i:Ω n):A (b,j)*centeredFraction p (F n b i)+L (b,j)-δ≤
      f b (centeredFraction p (F n b i)):=by
    unfold f publicBitCutoff
    split
    · next h=>linarith [small (b,j) _ h]
    · linarith [dom (b,j) _ (B b i).1 (B b i).2]
  have R(b:P→Bool):=persuasion_affine_charge (μ n b) (fun i=>centeredFraction p (F n b i))
    (w n b) (fun j=>q n (b,j)) (fun j=>A (b,j)) (fun j=>L (b,j)) δ (f b)
    (wn b) (row b) (mean b) (N b) (HP b)
  have pb(b:P→Bool):0≤publicManyProb p b:=(public_many_prob_pos p hp hp1 b).le
  have S:=sum_le_sum (s:=univ) (fun b (_:b∈(univ:Finset (P→Bool)))=>mul_le_mul_of_nonneg_left (R b) (pb b))
  have T:=mul_le_mul_of_nonneg_left S (show 0≤(n:ℝ)^(s+1) by positivity)
  have E:(∑ u:(P→Bool)×J,(n:ℝ)^(s+1)*publicManyProb p u.1*(∑ i,w n u.1 u.2 i)*(A u*q n u+L u-δ))=
      (n:ℝ)^(s+1)*(∑ b:P→Bool,publicManyProb p b*(∑ j,(∑ i,w n b j i)*(A (b,j)*q n (b,j)+L (b,j)-δ))):=by
    rw [Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl;intro b _
    conv_rhs=>rw [←mul_assoc,mul_sum]
    apply sum_congr rfl;intro j _;ring
  refine (sum_le_sum fun u _=>mul_le_mul_of_nonneg_left (sub_le_sub_right (Mono u) δ)
    (mul_nonneg (mul_nonneg (by positivity) (pb u.1)) (sum_nonneg fun i _=>wn u.1 u.2 i))).trans ?_
  rw [E]
  exact T.trans (by simpa [mul_comm] using U (Ω n) (μ n) (F n) mn ms M)
#print axioms public_many_outward_affine_upper
end
end DecisionDispatch
