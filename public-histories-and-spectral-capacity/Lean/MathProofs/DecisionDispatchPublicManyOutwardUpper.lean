import MathProofs.DecisionDispatchPublicManyCertificate
import MathProofs.DecisionDispatchPublicManyOutwardAffine
import MathProofs.DecisionDispatchPersuasionEvenRegion
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {P J:Type} [Fintype P] [DecidableEq P] [Fintype J]
theorem public_many_odd_outward_necessary (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ)
    (mass y:(P→Bool)→J→ℝ) (bn:∀ b j,0 ≤ mass b j)
    (yl:∀ b j,-p≤y b j) (yu:∀ b j,y b j≤1-p)
    (Ω:ℕ→Type) [∀ n,Fintype (Ω n)]
    (μ:∀ n,(P→Bool)→Ω n→ℝ) (F:∀ n,(P→Bool)→Ω n→Fin n→Bool)
    (w:∀ n,(P→Bool)→J→Ω n→ℝ) (q:ℕ→(P→Bool)×J→ℝ)
    (valid:∀ᶠ n:ℕ in atTop,
      (∀ b i,0≤μ n b i)∧(∀ b,∑ i,μ n b i=1)∧
      biasedMarginal p (publicManyMass p (μ n)) (publicManyFact (F n)) (2*(s+1)+1)∧
      (∀ b j i,0≤w n b j i)∧(∀ b i,∑ j,w n b j i≤μ n b i)∧
      (∀ b j,q n (b,j)*(∑ i,w n b j i)=∑ i,w n b j i*centeredFraction p (F n b i)))
    (bm:∀ u:(P→Bool)×J,Tendsto (fun n:ℕ=>(n:ℝ)^(s+1)*(∑ i,w n u.1 u.2 i)) atTop (𝓝 (mass u.1 u.2)))
    (out:∀ᶠ n:ℕ in atTop,∀ u,y u.1 u.2*(q n u-y u.1 u.2)≥0):
    ∃ x:(P→Bool)→ℝ×ℝ,(∀ b,x b∈persuasionJoint p (1-p) (2*(s+1)) (mass b) (y b))∧
      publicManyRegionClosed p (((s+1).factorial:ℝ)*(p*(1-p))^(s+1)) true x:=by
  by_contra bad
  obtain ⟨C,D,γ,gn,H,A,L,dom,low⟩:=public_many_region_certificate p _ hp hp1 (s+1) mass y bn yl yu bad
  have pb(b:P→Bool):0≤publicManyProb p b:=(public_many_prob_pos p hp hp1 b).le
  have W(u:(P→Bool)×J):Tendsto (fun n:ℕ=>(n:ℝ)^(s+1)*publicManyProb p u.1*(∑ i,w n u.1 u.2 i)) atTop
      (𝓝 (publicManyProb p u.1*mass u.1 u.2)):=by
    convert (bm u).const_mul (publicManyProb p u.1) using 1
    ext n;ring
  let a(u:(P→Bool)×J):ℝ:=if 0<A u*y u.1 u.2+L u then A u else 0
  let c(u:(P→Bool)×J):ℝ:=if 0<A u*y u.1 u.2+L u then L u else 0
  have L0(u:(P→Bool)×J):L u≤0:=by
    have Q:=dom u 0 (by linarith) (by linarith)
    simpa [zero_pow (by omega : 2*(s+1)≠0)] using Q
  have Dom(u:(P→Bool)×J)(t:ℝ)(tl:-p≤t)(tu:t≤1-p):
      a u*t+c u≤(C+publicManyPrice γ u.1+D*t)*t^(2*(s+1)):=by
    unfold a c
    split_ifs
    · exact dom u t tl tu
    · simp only [zero_mul,zero_add]
      apply mul_nonneg _ (Even.pow_nonneg (show Even (2*(s+1)) from ⟨s+1,by omega⟩) _)
      have Q:0≤publicManyPrice γ u.1:=sum_nonneg fun i _=>gn (i,u.1 i)
      linarith [H t tl tu]
  have M:∀ᶠ n:ℕ in atTop,∀ u,a u*y u.1 u.2+c u≤a u*q n u+c u:=by
    filter_upwards [out] with n N
    intro u;unfold a c
    split_ifs with h
    · have P:0<A u*y u.1 u.2:=by linarith [L0 u]
      have Q:0≤A u*(q n u-y u.1 u.2):=by
        rcases mul_pos_iff.mp P with ⟨ap,yp⟩|⟨an,yn⟩
        · exact mul_nonneg ap.le (nonneg_of_mul_nonneg_right (N u) yp)
        · exact mul_nonneg_of_nonpos_of_nonpos an.le (nonpos_of_mul_nonneg_right (N u) yn)
      linarith
    · simp
  have inc:(∑ u,publicManyProb p u.1*mass u.1 u.2*(A u*y u.1 u.2+L u))≤
      ∑ u,publicManyProb p u.1*mass u.1 u.2*(a u*y u.1 u.2+c u):=by
    apply sum_le_sum;intro u _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pb _) (bn _ _))
    unfold a c;split_ifs with h
    · exact le_rfl
    · simpa using le_of_not_gt h
  have U:=public_many_outward_affine_upper p hp hp1 s C D γ H gn a c
    (fun u=>publicManyProb p u.1*mass u.1 u.2) (fun u=>y u.1 u.2)
    (fun u=>mul_nonneg (pb _) (bn _ _)) Dom Ω μ F w q valid W M
  linarith
#print axioms public_many_odd_outward_necessary
end
end DecisionDispatch
