import MathProofs.DecisionDispatchPublicManyRegion
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {P J:Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
theorem public_many_region_contract (p B r:ℝ) (hp:0<p) (hp1:p<1) (Bp:0<B) (rp:0<r) (ru:r<1)
    (odd:Bool) (x:(P→Bool)→ℝ×ℝ) (H:publicManyRegionClosed p B odd x):
    publicManyRegionStrict p B odd (fun b=>r • x b):=by
  have E:publicManySelectedEven p (fun b=>r • x b)=r*publicManySelectedEven p x:=by
    unfold publicManySelectedEven;rw [mul_sum];apply sum_congr rfl;intro b _;simp [smul_eq_mul];ring
  have O:publicManySelectedOdd p (fun b=>r • x b)=r*publicManySelectedOdd p x:=by
    unfold publicManySelectedOdd;rw [mul_sum];apply sum_congr rfl;intro b _;simp [smul_eq_mul];ring
  have R(z:ℝ)(h:z≤B):r*z<B:=(mul_le_mul_of_nonneg_left h rp.le).trans_lt (by nlinarith)
  cases odd
  · simp only [publicManyRegionStrict,Bool.false_eq_true,if_false,E]
    exact R _ H
  · simp only [publicManyRegionStrict,if_true,E,O]
    simp only [publicManyRegionClosed,if_true] at H
    refine ⟨?_,?_⟩
    · intro i v
      have E:publicManySlice i v (fun z=>publicManyProb p z*(r • x z).2)=r*publicManySlice i v (fun z=>publicManyProb p z*(x z).2):=by
        rw [←public_many_slice_mul]
        unfold publicManySlice;apply sum_congr rfl;intro z _;simp [smul_eq_mul];split <;> ring
      have P:0<bernProb p v:=by cases v <;> simp [bernProb,hp,sub_pos.mpr hp1]
      rw [E]
      have C:=mul_le_mul_of_nonneg_left (H.1 i v) rp.le
      exact C.trans_lt (mul_lt_mul_of_pos_right ru (mul_pos Bp P) |>.trans_eq (one_mul _))
    · have M:=persuasion_residual_scale p (1-p) r (publicManySelectedOdd p x) rp.le
      unfold persuasionResidual at M
      rw [M,←mul_add]
      exact R _ H.2
/-- Closed frontier tolerance: every feasible boundary posterior vector is
approximated simultaneously at every sufficiently large finite horizon. -/
theorem public_many_region_boundary (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ) (hs:0<s)
    (odd:Bool) (mass y:(P→Bool)→J→ℝ) (bn:∀ b j,0 ≤ mass b j)
    (x:(P→Bool)→ℝ×ℝ) (hx:∀ b,x b∈persuasionJoint p (1-p) (2*s) (mass b) (y b))
    (cap:publicManyRegionClosed p ((s.factorial:ℝ)*(p*(1-p))^s) odd x)
    (ε:ℝ) (ep:0<ε):
    ∀ᶠ n:ℕ in atTop,∃ (Ω:Type) (_:Fintype Ω) (μ:(P→Bool)→Ω→ℝ) (F:(P→Bool)→Ω→Fin n→Bool)
        (w:(P→Bool)→J→Ω→ℝ),
        (∀ b v,0≤μ b v)∧(∀ b,∑ v,μ b v=1)∧
        biasedMarginal p (publicManyMass p μ) (publicManyFact F) (publicBitOrder s odd)∧
        (∀ b v,(∀ j,0≤w b j v)∧(∑ j,w b j v)≤μ b v)∧
        (∀ b j,|(n:ℝ)^s*(∑ v,w b j v)-mass b j|<ε)∧
        (∀ b j,0 < mass b j→|(∑ v,w b j v*centeredFraction p (F b v))/(∑ v,w b j v)-y b j|<ε):=by
  let M:ℝ:=1+∑ u:(P→Bool)×J,mass u.1 u.2
  have MP:0<M:=by unfold M;have T:0≤∑ u:(P→Bool)×J,mass u.1 u.2:=sum_nonneg fun u _=>bn _ _;linarith
  let δ:=min (ε/(2*M)) (1/2)
  have dp:0<δ:=lt_min (div_pos ep (by positivity)) (by norm_num)
  have du:δ≤1/2:=min_le_right _ _
  have de:δ≤ε/(2*M):=min_le_left _ _
  let r:=1-δ
  have rp:0<r:=by dsimp [r];linarith
  have ru:r<1:=by dsimp [r];linarith
  have BP:0<(s.factorial:ℝ)*(p*(1-p))^s:=mul_pos (by positivity) (pow_pos (mul_pos hp (sub_pos.mpr hp1)) _)
  obtain ⟨I,inst,w,t,L,c,a,V,Y⟩:=public_many_region_strict_lower p hp hp1 s hs odd
    (fun b j=>r*mass b j) y (fun b j=>mul_nonneg rp.le (bn b j)) (fun b=>r • x b)
    (fun b=>persuasion_joint_scale p (1-p) r (2*s) (mass b) (y b) (x b) (hx b))
    (public_many_region_contract p _ r hp hp1 BP rp ru odd x cap)
  letI:Fintype I:=inst
  have Q:∀ᶠ n:ℕ in atTop,∀ b j,0 < mass b j→
    |(∑ v,publicManyRow s (a b) (w b) (L b) n j v*centeredFraction p (biasedOrbitFact (publicManyFacts p s (c b) (t b) n) v))/
    (∑ v,publicManyRow s (a b) (w b) (L b) n j v)-y b j|<ε:=by
    apply Filter.eventually_all.mpr;intro b
    apply Filter.eventually_all.mpr;intro j
    by_cases H:0 < mass b j
    · have C:=Y b j (mul_pos rp H)
      filter_upwards [(Metric.tendsto_nhds.mp C) ε ep] with n N _
      simpa [Real.dist_eq] using N
    · exact Filter.Eventually.of_forall fun n h=>(H h).elim
  filter_upwards [V,Q] with n H K
  refine ⟨ManyState s I×Equiv.Perm (Fin n),inferInstance,
    fun b=>biasedOrbitMass (publicManyWeights s (a b) (w b) n),
    fun b=>biasedOrbitFact (publicManyFacts p s (c b) (t b) n),
    fun b=>publicManyRow s (a b) (w b) (L b) n,
    H.1,H.2.1,H.2.2.1,H.2.2.2.1,?_,K⟩
  intro b j
  rw [H.2.2.2.2 b j]
  have E:r*mass b j-mass b j= -(δ*mass b j):=by unfold r;ring
  rw [E,abs_neg,abs_of_nonneg (mul_nonneg dp.le (bn b j))]
  have C:mass b j≤M:=by
    have T:mass b j≤∑ u:(P→Bool)×J,mass u.1 u.2:=single_le_sum (fun (u:(P→Bool)×J) _=>bn u.1 u.2) (mem_univ (b,j))
    unfold M;linarith
  calc
    _≤δ*M:=mul_le_mul_of_nonneg_left C dp.le
    _≤ε/2:=by have T:δ*(2*M)≤ε:=(le_div_iff₀ (by positivity)).mp de;linarith
    _<ε:=by linarith
#print axioms public_many_region_contract
#print axioms public_many_region_boundary
end
end DecisionDispatch
