import MathProofs.DecisionDispatchPublicManyBoundary
import MathProofs.DecisionDispatchPersuasionThresholdPerturb
namespace DecisionDispatch
open Finset Filter Topology Set
noncomputable section
variable {P J:Type} [Fintype P] [DecidableEq P] [Fintype J]
theorem public_many_outward_perturb (p B:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ) (odd:Bool)
    (mass y:(P→Bool)→J→ℝ) (yl:∀ z j,-p<y z j) (yu:∀ z j,y z j<1-p)
    (yn:∀ z j,y z j≠0)
    (x:(P→Bool)→ℝ×ℝ) (hx:∀ z,x z∈persuasionJoint p (1-p) (2*s) (mass z) (y z))
    (strict:publicManyRegionStrict p B odd x):
    ∃ y' : (P→Bool)→J→ℝ, ∃ x' : (P→Bool)→ℝ×ℝ,
      (∀ z,x' z∈persuasionJoint p (1-p) (2*s) (mass z) (y' z))∧
      publicManyRegionStrict p B odd x' ∧ (∀ z j,0<y z j*(y' z j-y z j)):=by
  let t(z:P→Bool)(j:J):ℝ:=if 0<y z j then 1-p else -p
  let Y(z:P→Bool):ℝ×ℝ:=∑ j,mass z j • ((t z j)^(2*s+1),(t z j)^(2*s))
  let X(δ:ℝ)(z:P→Bool):ℝ×ℝ:=(1-δ) • x z+δ • Y z
  have X0:X 0=x:=by funext z;simp [X]
  have E:Continuous (fun δ=>publicManySelectedEven p (X δ)):=by unfold publicManySelectedEven X;fun_prop
  have O:Continuous (fun δ=>publicManySelectedOdd p (X δ)):=by unfold publicManySelectedOdd X;fun_prop
  have S(i:P)(b:Bool):Continuous (fun δ=>publicManySlice i b (fun z=>publicManyProb p z*(X δ z).2)):=by
    unfold publicManySlice;apply continuous_finset_sum;intro z _
    split
    · unfold X;fun_prop
    · exact continuous_const
  have K:∀ᶠ δ:ℝ in 𝓝 (0:ℝ),publicManyRegionStrict p B odd (X δ):=by
    cases odd
    · change publicManySelectedEven p x<B at strict
      have h:(fun δ=>publicManySelectedEven p (X δ)) 0<B:=by change publicManySelectedEven p (X 0)<B;rw [X0];exact strict
      exact E.continuousAt.eventually_lt tendsto_const_nhds h
    · change (∀ i v,publicManySlice i v (fun b=>publicManyProb p b*(x b).2)<B*bernProb p v)∧
        publicManySelectedEven p x+max (publicManySelectedOdd p x/p) (-publicManySelectedOdd p x/(1-p))<B at strict
      have U:∀ᶠ δ:ℝ in 𝓝 (0:ℝ),∀ i v,publicManySlice i v (fun b=>publicManyProb p b*(X δ b).2)<B*bernProb p v:=by
        apply Filter.eventually_all.mpr;intro i;apply Filter.eventually_all.mpr;intro v
        apply (S i v).continuousAt.eventually_lt tendsto_const_nhds
        change publicManySlice i v (fun b=>publicManyProb p b*(X 0 b).2)<B*bernProb p v;rw [X0];exact strict.1 i v
      have C:Continuous (fun δ=>publicManySelectedEven p (X δ)+max (publicManySelectedOdd p (X δ)/p) (-publicManySelectedOdd p (X δ)/(1-p))):=by fun_prop
      have V:∀ᶠ δ:ℝ in 𝓝 (0:ℝ),publicManySelectedEven p (X δ)+max (publicManySelectedOdd p (X δ)/p) (-publicManySelectedOdd p (X δ)/(1-p))<B:=by
        apply C.continuousAt.eventually_lt tendsto_const_nhds
        change publicManySelectedEven p (X 0)+max (publicManySelectedOdd p (X 0)/p) (-publicManySelectedOdd p (X 0)/(1-p))<B;rw [X0];exact strict.2
      exact U.and V
  have K':∀ᶠ δ:ℝ in 𝓝[Set.Ioi 0] (0:ℝ),publicManyRegionStrict p B odd (X δ):=K.filter_mono nhdsWithin_le_nhds
  have L:∀ᶠ δ:ℝ in 𝓝[Set.Ioi 0] (0:ℝ),0<δ∧δ<1:=
    (show ∀ᶠ δ:ℝ in 𝓝[Set.Ioi 0] (0:ℝ),0<δ from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ,h,dp,du⟩:=(K'.and L).exists
  refine ⟨fun z j=>(1-δ)*y z j+δ*t z j,X δ,?_,h,?_⟩
  · intro z
    exact persuasion_shift_means p (1-p) (2*s) (mass z) (y z) (t z) (x z) (hx z)
      (fun j=>by unfold t;split <;> linarith) (fun j=>by unfold t;split <;> linarith) δ dp.le du.le
  · intro z j
    have Eq:y z j*((1-δ)*y z j+δ*t z j-y z j)=δ*(y z j*(t z j-y z j)):=by ring
    rw [Eq];apply mul_pos dp
    unfold t;split
    next h=>exact mul_pos h (sub_pos.mpr (yu z j))
    next h=>exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt h) (yn z j)) (sub_neg.mpr (yl z j))
#print axioms public_many_outward_perturb
end
end DecisionDispatch
