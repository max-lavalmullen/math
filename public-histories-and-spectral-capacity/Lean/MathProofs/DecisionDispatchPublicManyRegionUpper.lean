import MathProofs.DecisionDispatchPublicManyCertificate
import MathProofs.DecisionDispatchPublicManyAffineUpper
import MathProofs.DecisionDispatchPersuasionEvenRegion
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {P J:Type} [Fintype P] [DecidableEq P] [Fintype J]
theorem public_many_odd_region_necessary (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ)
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
    (ym:∀ u,Tendsto (fun n=>q n u) atTop (𝓝 (y u.1 u.2))):
    ∃ x:(P→Bool)→ℝ×ℝ,(∀ b,x b∈persuasionJoint p (1-p) (2*(s+1)) (mass b) (y b))∧
      publicManyRegionClosed p (((s+1).factorial:ℝ)*(p*(1-p))^(s+1)) true x:=by
  by_contra bad
  obtain ⟨C,D,γ,gn,H,A,L,dom,low⟩:=public_many_region_certificate p _ hp hp1 (s+1) mass y bn yl yu bad
  have pb(b:P→Bool):0≤publicManyProb p b:=(public_many_prob_pos p hp hp1 b).le
  have W(u:(P→Bool)×J):Tendsto (fun n:ℕ=>(n:ℝ)^(s+1)*publicManyProb p u.1*(∑ i,w n u.1 u.2 i)) atTop
      (𝓝 (publicManyProb p u.1*mass u.1 u.2)):=by
    convert (bm u).const_mul (publicManyProb p u.1) using 1
    ext n;ring
  have U:=public_many_affine_upper p hp hp1 s C D γ H gn A L
    (fun u=>publicManyProb p u.1*mass u.1 u.2) (fun u=>y u.1 u.2)
    (fun u=>mul_nonneg (pb _) (bn _ _)) dom Ω μ F w q valid W ym
  linarith
#print axioms public_many_odd_region_necessary
end
end DecisionDispatch
