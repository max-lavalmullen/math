import MathProofs.DecisionDispatchPublicManySignals
import MathProofs.DecisionDispatchPublicManyFinite
import MathProofs.DecisionDispatchPersuasionBoundary
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {P J:Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
def publicManySelectedEven (p:ℝ) (x:(P→Bool)→ℝ×ℝ):ℝ:=∑ z,publicManyProb p z*(x z).2
def publicManySelectedOdd (p:ℝ) (x:(P→Bool)→ℝ×ℝ):ℝ:=∑ z,publicManyProb p z*(x z).1
def publicManyRegionStrict (p B:ℝ) (odd:Bool) (x:(P→Bool)→ℝ×ℝ):Prop:=
  if odd then (∀ i v,publicManySlice i v (fun z=>publicManyProb p z*(x z).2)<B*bernProb p v)∧
    publicManySelectedEven p x+max (publicManySelectedOdd p x/p) (-publicManySelectedOdd p x/(1-p))<B
  else publicManySelectedEven p x<B
def publicManyRegionClosed (p B:ℝ) (odd:Bool) (x:(P→Bool)→ℝ×ℝ):Prop:=
  if odd then (∀ i v,publicManySlice i v (fun z=>publicManyProb p z*(x z).2)≤B*bernProb p v)∧
    publicManySelectedEven p x+max (publicManySelectedOdd p x/p) (-publicManySelectedOdd p x/(1-p))≤B
  else publicManySelectedEven p x≤B
theorem public_many_region_strict_lower (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ) (hs:0<s)
    (odd:Bool) (mass y:(P→Bool)→J→ℝ) (bn:∀ b j,0 ≤ mass b j)
    (z:(P→Bool)→ℝ×ℝ) (hz:∀ b,z b∈persuasionJoint p (1-p) (2*s) (mass b) (y b))
    (cap:publicManyRegionStrict p ((s.factorial:ℝ)*(p*(1-p))^s) odd z):
    ∃ (I:Type) (_:Fintype I) (w t:(P→Bool)→I→ℝ) (L:(P→Bool)→I→Option J)
      (x:(P→Bool)→SignedCenter s⊕Bool→ℝ) (a:(P→Bool)→ℕ→SignedCenter s⊕Bool→ℝ),
      (∀ᶠ n:ℕ in atTop,
        (∀ b (v:ManyState s I×Equiv.Perm (Fin n)),0≤biasedOrbitMass (publicManyWeights s (a b) (w b) n) v)∧
        (∀ b,∑ v:ManyState s I×Equiv.Perm (Fin n),biasedOrbitMass (publicManyWeights s (a b) (w b) n) v=1)∧
        biasedMarginal p
          (publicManyMass p (fun b=>biasedOrbitMass (J:=Fin n) (publicManyWeights s (a b) (w b) n)))
          (publicManyFact (fun b=>biasedOrbitFact (publicManyFacts p s (x b) (t b) n))) (publicBitOrder s odd)∧
        (∀ b v,(∀ j,0≤publicManyRow s (a b) (w b) (L b) n j v)∧
          (∑ j,publicManyRow s (a b) (w b) (L b) n j v)≤biasedOrbitMass (publicManyWeights s (a b) (w b) n) v)∧
        (∀ b j,(n:ℝ)^s*(∑ v,publicManyRow s (a b) (w b) (L b) n j v)=mass b j))∧
      (∀ b j,0 < mass b j→Tendsto (fun n:ℕ=>
          (∑ v,publicManyRow s (a b) (w b) (L b) n j v*centeredFraction p
            (biasedOrbitFact (publicManyFacts p s (x b) (t b) n) v))/
          (∑ v,publicManyRow s (a b) (w b) (L b) n j v)) atTop (𝓝 (y b j))):=by
  obtain ⟨I,inst,w,t,L,wn,tl,tu,M,Y,O,E⟩:=public_many_joint_finite p (1-p) s mass y bn z hz
  letI:Fintype I:=inst
  have C:(∑ b,publicManyProb p b*publicManyTailCost s w t b)+
      (if odd then max ((∑ b,publicManyProb p b*(∑ i,w b i*(t b i)^(2*s+1)))/p)
      (-(∑ b,publicManyProb p b*(∑ i,w b i*(t b i)^(2*s+1)))/(1-p)) else 0)<(s.factorial:ℝ)*(p*(1-p))^s:=by
    simp_rw [E,O]
    cases odd
    · simpa [publicManyRegionStrict,publicManySelectedEven] using cap
    · simpa [publicManySelectedEven,publicManySelectedOdd] using (show publicManyRegionStrict p _ true z from cap).2
  have S:odd=true→∀ i v,publicManySlice i v (fun b=>publicManyProb p b*publicManyTailCost s w t b)<
    (s.factorial:ℝ)*(p*(1-p))^s*bernProb p v:=by
    intro h i v;subst odd;simp_rw [E];exact cap.1 i v
  obtain ⟨u,v,d,ul,uu,vn,dc,bal,sl,po⟩:=public_many_complete p hp hp1 s odd w t _ C S
  let W:=fun b=>Sum.elim (w b) (fun _:Unit=>v b)
  let T:=fun b=>Sum.elim (t b) (fun _:Unit=>u)
  let LL:=fun b=>Sum.elim (L b) (fun _:Unit=>none)
  have N(b:P→Bool)(i:I⊕Unit):0≤W b i:=by cases i with
    | inl i=>exact wn b i
    | inr i=>exact vn b
  have LB(b:P→Bool)(i:I⊕Unit):-p≤T b i:=by cases i with
    | inl i=>exact tl b i
    | inr i=>exact ul
  have UB(b:P→Bool)(i:I⊕Unit):T b i≤1-p:=by cases i with
    | inl i=>exact tu b i
    | inr i=>exact uu
  obtain ⟨x,a,A,V⟩:=public_many_signal_realization p hp hp1 s hs odd d W T N LB UB bal dc po (fun h i b=>sl i b h) LL
  have MM(b:P→Bool)(j:J):persuasionRareMass (W b) (LL b) j=mass b j:=by
    simp [persuasionRareMass,W,LL,Fintype.sum_sum_type] at *;exact M b j
  have YY(b:P→Bool)(j:J)(hj:0 < mass b j):persuasionRareMean (W b) (T b) (LL b) j=y b j:=by
    simpa [persuasionRareMean,persuasionRareMass,W,T,LL,Fintype.sum_sum_type] using Y b j hj
  refine ⟨I⊕Unit,inferInstance,W,T,LL,x,a,?_,?_⟩
  · filter_upwards [A] with n H
    exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,fun b j=>by rw [H.2.2.2.2 b j,MM]⟩
  · intro b j hj
    have H:=V b j (by rw [MM];exact hj)
    rwa [YY b j hj] at H
#print axioms public_many_region_strict_lower
end
end DecisionDispatch
