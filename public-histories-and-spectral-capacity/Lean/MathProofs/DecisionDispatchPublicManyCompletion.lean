import MathProofs.DecisionDispatchPublicManyRealization
namespace DecisionDispatch
open Finset
noncomputable section
variable {P I:Type} [Fintype P] [DecidableEq P] [Fintype I]
/-- Every strict raw spectral demand array can be completed by one
unselected endpoint per history; the central deficits need not be
nonnegative. -/
theorem public_many_complete (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ)
    (odd:Bool) (w t:(P→Bool)→I→ℝ)
    (B:ℝ)
    (cap:(∑ z,publicManyProb p z*publicManyTailCost s w t z)+
      (if odd then max ((∑ z,publicManyProb p z*(∑ i,w z i*(t z i)^(2*s+1)))/p)
      (-(∑ z,publicManyProb p z*(∑ i,w z i*(t z i)^(2*s+1)))/(1-p)) else 0)<B)
    (slice:odd=true→∀ i v,publicManySlice i v (fun z=>publicManyProb p z*publicManyTailCost s w t z)<B*bernProb p v):
    ∃ u:ℝ,∃ v d:(P→Bool)→ℝ,-p≤u∧u≤1-p∧(∀ z,0≤v z)∧(∀ z,d z<B)∧
      (let W:=fun z=>Sum.elim (w z) (fun _:Unit=>v z)
       let T:=fun z=>Sum.elim (t z) (fun _:Unit=>u)
       (odd=true→∑ z,publicManyProb p z*(∑ i,W z i*(T z i)^(2*s+1))=0)∧
       (∀ i b,odd=true→publicManySlice i b (fun z=>publicManyProb p z*(publicManyTailCost s W T z-d z))=0)∧
       (∑ z,publicManyProb p z*(publicManyTailCost s W T z-d z))=0):=by
  cases odd
  · let A:=∑ z,publicManyProb p z*publicManyTailCost s w t z
    refine ⟨0,fun _=>0,fun _=>A,by linarith,by linarith,fun _=>le_rfl,fun _=>?_,?_⟩
    · simpa [A] using cap
    · dsimp only
      constructor
      · intro h;cases h
      constructor
      · intro i b h;cases h
      have E(z:P→Bool):publicManyTailCost s (fun z=>Sum.elim (w z) (fun _:Unit=>(0:ℝ)))
        (fun z=>Sum.elim (t z) (fun _:Unit=>(0:ℝ))) z=publicManyTailCost s w t z:=by
        simp [publicManyTailCost,Fintype.sum_sum_type]
      simp_rw [E,mul_sub,sum_sub_distrib,←sum_mul,public_many_prior_sum,one_mul]
      exact sub_self A
  · obtain ⟨u,v,d,ul,uu,vn,dc,bal,sl,po⟩:=public_many_odd_capacity p hp hp1 s
      (publicManyTailCost s w t) (fun z=>∑ i,w z i*(t z i)^(2*s+1)) B (slice rfl) (by simpa using cap)
    refine ⟨u,v,d,ul,uu,vn,dc,?_⟩
    have E(z:P→Bool)(j:ℕ):(∑ i:I⊕Unit,(Sum.elim (w z) (fun _:Unit=>v z) i)*
        (Sum.elim (t z) (fun _:Unit=>u) i)^j)=(∑ i,w z i*(t z i)^j)+v z*u^j:=by
      simp [Fintype.sum_sum_type]
    simp only [publicManyTailCost] at *
    simp_rw [E]
    exact ⟨fun _=>bal,fun i b _=>sl i b,po⟩
#print axioms public_many_complete
end
end DecisionDispatch
