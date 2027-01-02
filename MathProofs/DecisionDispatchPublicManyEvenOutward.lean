import MathProofs.DecisionDispatchPublicManyRegionUpper
import MathProofs.DecisionDispatchPersuasionEvenOutward
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {P J:Type} [Fintype P] [DecidableEq P] [Fintype J]
theorem public_many_even_outward_necessary (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ)
    (mass y:(P→Bool)→J→ℝ) (bn:∀ b j,0 ≤ mass b j)
    (yl:∀ b j,-p≤y b j) (yu:∀ b j,y b j≤1-p)
    (Ω:ℕ→Type) [∀ n,Fintype (Ω n)]
    (μ:∀ n,(P→Bool)→Ω n→ℝ) (F:∀ n,(P→Bool)→Ω n→Fin n→Bool)
    (w:∀ n,(P→Bool)→J→Ω n→ℝ) (q:ℕ→(P→Bool)×J→ℝ)
    (valid:∀ᶠ n:ℕ in atTop,
      (∀ b i,0≤μ n b i)∧(∀ b,∑ i,μ n b i=1)∧
      biasedMarginal p (publicManyMass p (μ n)) (publicManyFact (F n)) (2*(s+1))∧
      (∀ b j i,0≤w n b j i)∧(∀ b i,∑ j,w n b j i≤μ n b i)∧
      (∀ b j,q n (b,j)*(∑ i,w n b j i)=∑ i,w n b j i*centeredFraction p (F n b i)))
    (bm:∀ u:(P→Bool)×J,Tendsto (fun n:ℕ=>(n:ℝ)^(s+1)*(∑ i,w n u.1 u.2 i)) atTop (𝓝 (mass u.1 u.2)))
    (out:∀ᶠ n:ℕ in atTop,∀ u,y u.1 u.2*(q n u-y u.1 u.2)≥0):
    ∃ x:(P→Bool)→ℝ×ℝ,(∀ b,x b∈persuasionJoint p (1-p) (2*(s+1)) (mass b) (y b))∧
      publicManyRegionClosed p (((s+1).factorial:ℝ)*(p*(1-p))^(s+1)) false x:=by
  let W(n:ℕ)(u:(P→Bool)×J)(v:(P→Bool)×Ω n):ℝ:=if u.1=v.1 then publicManyProb p v.1*w n v.1 u.2 v.2 else 0
  have pp(b:P→Bool):0≤publicManyProb p b:=(public_many_prob_pos p hp hp1 b).le
  have rows(n:ℕ)(u:(P→Bool)×J)(f:Ω n→(P→Bool)→ℝ):
      (∑ v:(P→Bool)×Ω n,W n u v*f v.2 v.1)=publicManyProb p u.1*(∑ i,w n u.1 u.2 i*f i u.1):=by
    rw [Fintype.sum_prod_type,mul_sum]
    classical
    calc
      _=∑ b:P→Bool,if u.1=b then ∑ i,publicManyProb p b*w n b u.2 i*f i b else 0:=by
        apply sum_congr rfl;intro b _;by_cases h:u.1=b <;> simp [W,h]
      _=_:=by simp [←mul_assoc,←mul_sum]
  have rowmass(n:ℕ)(u:(P→Bool)×J):
      (∑ v:(P→Bool)×Ω n,W n u v)=publicManyProb p u.1*(∑ i,w n u.1 u.2 i):=by
    simpa using rows n u (fun _ _=>1)
  have bm' (u:(P→Bool)×J):Tendsto (fun n:ℕ=>(n:ℝ)^(s+1)*(∑ v:(P→Bool)×Ω n,W n u v)) atTop
      (𝓝 (publicManyProb p u.1*mass u.1 u.2)):=by
    convert (bm u).const_mul (publicManyProb p u.1) using 1
    ext n;rw [rowmass];ring
  have U:=persuasion_even_outward_necessary p hp hp1 s
    (fun u:(P→Bool)×J=>publicManyProb p u.1*mass u.1 u.2) (fun u=>y u.1 u.2)
    (fun u=>mul_nonneg (pp _) (bn _ _)) (fun n=>(P→Bool)×Ω n)
    (fun n=>publicManyMass p (μ n)) (fun n v=>F n v.1 v.2) W q ?_ bm' out
  · let z(b:P→Bool)(j:J):ℝ×ℝ:=((y b j)^(2*(s+1)+1),(y b j)^(2*(s+1)))
    let x(b:P→Bool):ℝ×ℝ:=∑ j,mass b j • z b j
    refine ⟨x,fun b=>⟨z b,fun j=>?_,rfl⟩,?_⟩
    · exact subset_convexHull _ _ ⟨y b j,⟨yl b j,yu b j⟩,rfl⟩
    · change publicManySelectedEven p x≤_
      unfold publicManySelectedEven x
      simp only [Prod.snd_sum,Prod.smul_snd,smul_eq_mul,z]
      rw [Fintype.sum_prod_type] at U
      convert U using 1
      apply sum_congr rfl;intro b _;rw [mul_sum]
      apply sum_congr rfl;intro j _;ring
  · filter_upwards [valid] with n V
    obtain ⟨mn,ms,M,wn,row,mean⟩:=V
    refine ⟨fun v=>mul_nonneg (pp _) (mn _ _),?_,public_many_marginal_pool p _ _ _ M,?_,?_,?_⟩
    · simp only [publicManyMass,Fintype.sum_prod_type,←mul_sum,ms,mul_one]
      exact public_many_prior_sum p
    · intro u v;unfold W;split
      · exact mul_nonneg (pp _) (wn _ _ _)
      · exact le_rfl
    · intro v
      rw [Fintype.sum_prod_type]
      classical
      calc
        _=∑ b:P→Bool,if b=v.1 then ∑ j,publicManyProb p v.1*w n v.1 j v.2 else 0:=by
          apply sum_congr rfl;intro b _;by_cases h:b=v.1 <;> simp [W,h]
        _≤_:=by
          simp [publicManyMass,←mul_sum]
          exact mul_le_mul_of_nonneg_left (row _ _) (pp _)
    · intro u
      rw [rowmass,show (∑ i:(P→Bool)×Ω n,W n u i*centeredFraction p (F n i.1 i.2))=
        publicManyProb p u.1*(∑ i,w n u.1 u.2 i*centeredFraction p (F n u.1 i)) from rows n u (fun i b=>centeredFraction p (F n b i))]
      rw [←mean];ring
#print axioms public_many_even_outward_necessary
end
end DecisionDispatch
