import MathProofs.DecisionDispatchPublicManyOutwardPerturb
namespace DecisionDispatch
open Finset Filter Topology Set
noncomputable section
variable {P J:Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
theorem public_many_outward_strict_lower (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ) (hs:0<s)
    (odd:Bool) (mass y:(P→Bool)→J→ℝ) (bn:∀ z j,0 ≤ mass z j)
    (yl:∀ z j,-p<y z j) (yu:∀ z j,y z j<1-p) (yn:∀ z j,y z j≠0)
    (x:(P→Bool)→ℝ×ℝ) (hx:∀ z,x z∈persuasionJoint p (1-p) (2*s) (mass z) (y z))
    (cap:publicManyRegionStrict p ((s.factorial:ℝ)*(p*(1-p))^s) odd x):
    ∀ᶠ n:ℕ in atTop,∃ (Ω:Type) (_:Fintype Ω) (μ:(P→Bool)→Ω→ℝ) (F:(P→Bool)→Ω→Fin n→Bool)
        (w:(P→Bool)→J→Ω→ℝ),
        (∀ b v,0≤μ b v)∧(∀ b,∑ v,μ b v=1)∧
        biasedMarginal p (publicManyMass p μ) (publicManyFact F) (publicBitOrder s odd)∧
        (∀ b v,(∀ j,0≤w b j v)∧(∑ j,w b j v)≤μ b v)∧
        (∀ b j,(n:ℝ)^s*(∑ v,w b j v)=mass b j)∧
        (∀ b j,0 < mass b j→0 < y b j*((∑ v,w b j v*centeredFraction p (F b v))/(∑ v,w b j v)-y b j)):=by
  obtain ⟨y',x',X,C,O⟩:=public_many_outward_perturb p _ hp hp1 s odd mass y yl yu yn x hx cap
  obtain ⟨I,inst,w,t,L,c,a,V,Y⟩:=public_many_region_strict_lower p hp hp1 s hs odd mass y' bn x' X C
  letI:Fintype I:=inst
  have Q:∀ᶠ n:ℕ in atTop,∀ b j,0 < mass b j→0 < y b j*((∑ v,publicManyRow s (a b) (w b) (L b) n j v*centeredFraction p
      (biasedOrbitFact (publicManyFacts p s (c b) (t b) n) v))/(∑ v,publicManyRow s (a b) (w b) (L b) n j v)-y b j):=by
    apply Filter.eventually_all.mpr;intro b;apply Filter.eventually_all.mpr;intro j
    by_cases H:0 < mass b j
    · have K:=((Y b j H).sub_const (y b j)).const_mul (y b j)
      filter_upwards [(tendsto_const_nhds (x:=(0:ℝ))).eventually_lt K (O b j)] with n N _
      exact N
    · exact Filter.Eventually.of_forall fun n h=>(H h).elim
  filter_upwards [V,Q] with n H K
  exact ⟨ManyState s I×Equiv.Perm (Fin n),inferInstance,
    fun b=>biasedOrbitMass (publicManyWeights s (a b) (w b) n),
    fun b=>biasedOrbitFact (publicManyFacts p s (c b) (t b) n),
    fun b=>publicManyRow s (a b) (w b) (L b) n,H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2,K⟩
theorem public_many_outward_boundary (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ) (hs:0<s)
    (odd:Bool) (mass y:(P→Bool)→J→ℝ) (bn:∀ z j,0 ≤ mass z j)
    (yl:∀ z j,-p<y z j) (yu:∀ z j,y z j<1-p) (yn:∀ z j,y z j≠0)
    (x:(P→Bool)→ℝ×ℝ) (hx:∀ z,x z∈persuasionJoint p (1-p) (2*s) (mass z) (y z))
    (cap:publicManyRegionClosed p ((s.factorial:ℝ)*(p*(1-p))^s) odd x)
    (ε:ℝ) (ep:0<ε):
    ∀ᶠ n:ℕ in atTop,∃ (Ω:Type) (_:Fintype Ω) (μ:(P→Bool)→Ω→ℝ) (F:(P→Bool)→Ω→Fin n→Bool)
        (w:(P→Bool)→J→Ω→ℝ),
        (∀ b v,0≤μ b v)∧(∀ b,∑ v,μ b v=1)∧
        biasedMarginal p (publicManyMass p μ) (publicManyFact F) (publicBitOrder s odd)∧
        (∀ b v,(∀ j,0≤w b j v)∧(∑ j,w b j v)≤μ b v)∧
        (∀ b j,|(n:ℝ)^s*(∑ v,w b j v)-mass b j|<ε)∧
        (∀ b j,0 < mass b j→0 < y b j*((∑ v,w b j v*centeredFraction p (F b v))/(∑ v,w b j v)-y b j)):=by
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
  have V:=public_many_outward_strict_lower p hp hp1 s hs odd
    (fun b j=>r*mass b j) y (fun b j=>mul_nonneg rp.le (bn b j)) yl yu yn (fun b=>r • x b)
    (fun b=>persuasion_joint_scale p (1-p) r (2*s) (mass b) (y b) (x b) (hx b))
    (public_many_region_contract p _ r hp hp1 BP rp ru odd x cap)
  filter_upwards [V] with n H
  obtain ⟨Ω,inst,μ,F,w,V1,V2,V3,V4,Mass,O⟩:=H
  letI:Fintype Ω:=inst
  refine ⟨Ω,inst,μ,F,w,V1,V2,V3,V4,?_,fun b j h=>O b j (mul_pos rp h)⟩
  intro b j
  rw [Mass b j]
  have E:r*mass b j-mass b j= -(δ*mass b j):=by unfold r;ring
  rw [E,abs_neg,abs_of_nonneg (mul_nonneg dp.le (bn b j))]
  have C:mass b j≤M:=by
    have T:mass b j≤∑ u:(P→Bool)×J,mass u.1 u.2:=single_le_sum (fun (u:(P→Bool)×J) _=>bn u.1 u.2) (mem_univ (b,j))
    unfold M;linarith
  calc
    _≤δ*M:=mul_le_mul_of_nonneg_left C dp.le
    _≤ε/2:=by have T:δ*(2*M)≤ε:=(le_div_iff₀ (by positivity)).mp de;linarith
    _<ε:=by linarith
#print axioms public_many_outward_strict_lower
#print axioms public_many_outward_boundary
end
end DecisionDispatch
