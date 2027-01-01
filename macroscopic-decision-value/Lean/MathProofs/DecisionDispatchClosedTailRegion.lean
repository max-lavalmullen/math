import MathProofs.DecisionDispatchGeneralOperational
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
variable {I L:Type} [Fintype I] [DecidableEq I] [Fintype L]
/-- The closed budget is achievable in the asymptotic sense, including
zero budget and the boundary. A vanishing contraction and an auxiliary
macroscopic atom below the payoff cutoff ensure a strict positive budget. -/
theorem general_operational_closed_tail_region (s k:ℕ) (hs:0<s) (hk:2*s≤k) (hku:k≤2*s+1)
    (w θ:I→ℝ) (wn:∀ i,0≤w i) (hθ:∀ i,0≤θ i) (hθ1:∀ i,θ i≤1)
    (hb:∑ i,w i*(θ i)^(2*s)≤(s.factorial:ℝ))
    (f:L→ℝ→ℝ) (fc:∀ l,Continuous (f l)) (c ε:ℝ) (hc:0<c) (he:0<ε)
    (zero:∀ l t,t<c→f l t=0):
    ∀ᶠ n:ℕ in atTop,
      ∃ (ν:(((Fin s⊕Fin (s+1))⊕(I⊕Unit))×(Equiv.Perm (Fin n))×Bool)→ℝ)
        (G:(((Fin s⊕Fin (s+1))⊕(I⊕Unit))×(Equiv.Perm (Fin n))×Bool)→Fin n→Bool),
      (∀ i,0≤ν i)∧(∑ i,ν i=1)∧marginalUniform ν G k∧
      ∀ l, |(n:ℝ)^s*(∑ i,ν i*f l (factMagnitude (G i)/(n:ℝ)))-(∑ i,w i*f l (θ i))|<ε:=by
  classical
  let B:ℝ:=s.factorial
  let b:ℝ:=∑ i,w i*(θ i)^(2*s)
  have Bp:0<B:=by unfold B;positivity
  have bn:0≤b:=sum_nonneg fun i _=>mul_nonneg (wn i) (pow_nonneg (hθ i) _)
  let T (l:L):ℝ:=∑ i,w i*f l (θ i)
  let A:ℝ:=1+∑ l,|T l|
  have An:0<A:=by unfold A;have H:0≤∑ l,|T l|:=sum_nonneg fun l _=>abs_nonneg _;linarith
  let δ:=min (1/2:ℝ) (ε/(2*A))
  have dp:0<δ:=lt_min (by norm_num) (by positivity)
  have d1:δ≤1/2:=min_le_left _ _
  have dA:δ*A≤ε/2:=by
    calc
      _≤(ε/(2*A))*A:=mul_le_mul_of_nonneg_right (min_le_right _ _) An.le
      _=_:=by field_simp [An.ne'];ring
  let t:=min (c/2) (1/2)
  have tp:0<t:=lt_min (by positivity) (by norm_num)
  have tc:t<c:=(min_le_left _ _).trans_lt (by linarith)
  have t1:t≤1:=(min_le_right _ _).trans (by norm_num)
  let w':I⊕Unit→ℝ:=Sum.elim (fun i=>(1-δ)*w i) (fun _=>δ*B/(2*t^(2*s)))
  let θ':I⊕Unit→ℝ:=Sum.elim θ (fun _=>t)
  have wpos (i:I⊕Unit):0≤w' i:=by
    cases i with
    | inl i=>exact mul_nonneg (by linarith) (wn i)
    | inr i=>exact div_nonneg (by positivity) (by positivity)
  have θpos (i:I⊕Unit):0≤θ' i:=by cases i with | inl i=>exact hθ i | inr i=>exact tp.le
  have θ1 (i:I⊕Unit):θ' i≤1:=by cases i with | inl i=>exact hθ1 i | inr i=>exact t1
  have bd:∑ i,w' i*(θ' i)^(2*s)=(1-δ)*b+δ*B/2:=by
    rw [Fintype.sum_sum_type]
    simp only [w',θ',Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,PUnit.default_eq_unit,mul_assoc,←mul_sum]
    change (1-δ)*b+δ*B/(2*t^(2*s))*t^(2*s)=_
    field_simp [tp.ne']
    <;> ring
  have bd0:0<∑ i,w' i*(θ' i)^(2*s):=by
    rw [bd];have H:0≤(1-δ)*b:=mul_nonneg (by linarith) bn
    positivity
  have bd1:∑ i,w' i*(θ' i)^(2*s)<B:=by
    rw [bd]
    have E:=mul_le_mul_of_nonneg_left hb (show 0≤1-δ by linarith)
    change (1-δ)*b≤(1-δ)*B at E
    nlinarith [mul_pos dp Bp]
  have tar (l:L):∑ i,w' i*f l (θ' i)=(1-δ)*T l:=by
    rw [Fintype.sum_sum_type]
    simp only [w',θ',Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,PUnit.default_eq_unit,zero l t tc,mul_zero,add_zero,mul_assoc,←mul_sum,T]
  have err (l:L):|((1-δ)*T l)-T l|≤ε/2:=by
    rw [show (1-δ)*T l-T l= -(δ*T l) by ring,abs_neg,abs_mul,abs_of_pos dp]
    have H:|T l|≤∑ l',|T l'|:=Finset.single_le_sum (f:=fun j:L=>|T j|) (fun j _=>abs_nonneg (T j)) (mem_univ l)
    exact (mul_le_mul_of_nonneg_left (show |T l|≤A by unfold A;linarith) dp.le).trans dA
  have H:=general_operational_tail_region_attain s k hs hk hku w' θ' wpos θpos θ1 bd0 bd1 f fc c (ε/2) hc (by linarith) zero
  filter_upwards [H] with n hn
  obtain ⟨ν,G,νn,νs,M,P⟩:=hn
  refine ⟨ν,G,νn,νs,M,?_⟩
  intro l
  have E:=P l
  rw [tar l] at E
  have Z:=abs_sub_le ((n:ℝ)^s*(∑ i,ν i*f l (factMagnitude (G i)/(n:ℝ)))) ((1-δ)*T l) (T l)
  change |(n:ℝ)^s*(∑ i,ν i*f l (factMagnitude (G i)/(n:ℝ)))-T l|<ε
  linarith [err l]
#print axioms general_operational_closed_tail_region
end
end DecisionDispatch
