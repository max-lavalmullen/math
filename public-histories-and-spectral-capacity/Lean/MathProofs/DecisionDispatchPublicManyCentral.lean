import MathProofs.DecisionDispatchPublicBitCentral
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
/-- Arbitrarily large conditional central variance/moment is permitted:
a symmetric pair of remote normalized atoms supplies any excess in the
highest even moment, while its lower moments vanish. -/
theorem public_many_remote_pair_limit (s:ℕ) (D:ℝ) (j:ℕ) (hj:j≤2*s+1) :
    Tendsto (fun n:ℕ=> D/(2*((n:ℝ)+1)^(2*s))*
       (((n:ℝ)+1)^j+(-((n:ℝ)+1))^j)) atTop
       (𝓝 (if j=2*s then D else 0)):=by
  by_cases E:Even j
  · have P(x:ℝ):(-x)^j=x^j:=E.neg_pow x
    simp_rw [P]
    by_cases h:j=2*s
    · subst j
      simp only [if_pos rfl]
      have Q(n:ℕ):D/(2*((n:ℝ)+1)^(2*s))*(((n:ℝ)+1)^(2*s)+((n:ℝ)+1)^(2*s))=D:=by
        field_simp [show (n:ℝ)+1≠0 by positivity] <;> ring <;> simp
      simp_rw [Q];exact tendsto_const_nhds
    · have k:j<2*s:=by
        obtain ⟨a,ha⟩:=E
        omega
      simp only [if_neg h]
      have Q(n:ℕ):D/(2*((n:ℝ)+1)^(2*s))*(((n:ℝ)+1)^j+((n:ℝ)+1)^j)=D/((n:ℝ)+1)^(2*s-j):=by
        have H:(2*s:ℕ)=j+(2*s-j):=by omega
        rw [show ((n:ℝ)+1)^(2*s)=((n:ℝ)+1)^j*((n:ℝ)+1)^(2*s-j) by rw [←pow_add,←H]]
        field_simp [show (n:ℝ)+1≠0 by positivity] <;> ring <;> simp
      simp_rw [Q]
      have L:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
      have T:=((tendsto_pow_atTop (show 2*s-j≠0 by omega)).comp L)
      simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp T).const_mul D)
  · have O:Odd j:=Nat.not_even_iff_odd.mp E
    have h:j≠2*s:=by intro h;apply E;exact ⟨s,by omega⟩
    simp only [if_neg h]
    simp_rw [O.neg_pow,add_neg_cancel,mul_zero]
    exact tendsto_const_nhds
/-- The top even deficit may be negative. A finite, positive, spanning
central quadrature exists for every deficit strictly below the budget. -/
theorem public_many_central_nodes (s:ℕ) (hs:0<s) (v b:ℝ) (vp:0<v)
    (hb:b<(s.factorial:ℝ)*v^s):
    ∃ (x w:SignedCenter s⊕Bool→ℝ) (e:Fin (2*s+2)↪(SignedCenter s⊕Bool)),
      Function.Injective (x ∘ e) ∧ (∀ i,0<w i) ∧
      ∀ j:Fin (2*s+2),∑ i,w i*(x i)^(j:ℕ)=
        (Real.sqrt v)^(j:ℕ)*(hermiteWalk (s+1) (j:ℕ) 0:ℝ)-
        (if (j:ℕ)=2*s then b else 0):=by
  let B:ℝ:=(s.factorial:ℝ)*v^s
  have Bp:0<B:=by unfold B;positivity
  let b0:ℝ:=(max b 0+B)/2
  have b0p:0<b0:=by unfold b0;linarith [le_max_right b 0]
  have b0B:b0<B:=by unfold b0;have H:max b 0<B:=max_lt hb Bp;linarith
  have b0b:b<b0:=by unfold b0;linarith [le_max_left b 0]
  let D:=b0-b
  have Dp:0<D:=sub_pos.mpr b0b
  let r:=b0/B
  have rp:0<r:=div_pos b0p Bp
  have ru:r<1:=(div_lt_one Bp).mpr b0B
  let x0:=signedSpecNode s v
  let w0:=signedSpecWeight s hs r
  let Q(j:Fin (2*s+2)):ℝ:=(Real.sqrt v)^(j:ℕ)*(hermiteWalk (s+1) (j:ℕ) 0:ℝ)-
        (if (j:ℕ)=2*s then b else 0)
  let Q0(j:Fin (2*s+2)):ℝ:=(Real.sqrt v)^(j:ℕ)*(hermiteWalk (s+1) (j:ℕ) 0:ℝ)-
        (if (j:ℕ)=2*s then b0 else 0)
  let tail(n:ℕ)(j:Fin (2*s+2)):ℝ:=D/(2*((n:ℝ)+1)^(2*s))*(((n:ℝ)+1)^(j:ℕ)+(-((n:ℝ)+1))^(j:ℕ))
  have L(j:Fin (2*s+2)):Tendsto (fun n=>Q j-tail n j) atTop (𝓝 (Q0 j)):=by
    have H:=(tendsto_const_nhds (x:=Q j)).sub (public_many_remote_pair_limit s D j (by omega))
    convert H using 1
    unfold Q Q0 D
    split_ifs <;> ring
  obtain ⟨e,ei⟩:=signed_spec_spanning s hs v vp
  have RB:r*(s.factorial:ℝ)*v^s=b0:=by
    change (b0/B)*(s.factorial:ℝ)*v^s=b0
    rw [mul_assoc,show (s.factorial:ℝ)*v^s=B by rfl,div_mul_cancel₀ _ Bp.ne']
  obtain ⟨w,_,A⟩:=positive_spanning_moment_perturbation e (fun _=>x0) x0
    (fun n j=>Q j-tail n j) Q0 w0 (fun _=>tendsto_const_nhds) ei L
    (signed_spec_weight_pos s hs r rp ru)
    (fun j=>by unfold x0 w0 Q0;rw [signed_spec_moment s hs v r vp.le _ (by omega),RB])
  obtain ⟨n,hn⟩:=A.exists
  let X:SignedCenter s⊕Bool→ℝ:=Sum.elim x0 (fun t=>if t then (n:ℝ)+1 else -((n:ℝ)+1))
  let W:SignedCenter s⊕Bool→ℝ:=Sum.elim (w n) (fun _=>D/(2*((n:ℝ)+1)^(2*s)))
  let E:Fin (2*s+2)↪(SignedCenter s⊕Bool):=e.trans Function.Embedding.inl
  refine ⟨X,W,E,ei,?_,?_⟩
  · intro i;cases i with
    | inl i=>exact hn.1 i
    | inr i=>exact div_pos Dp (by positivity)
  · intro j
    rw [Fintype.sum_sum_type]
    change (∑ i,w n i*(x0 i)^(j:ℕ))+(∑ t:Bool,W (Sum.inr t)*(X (Sum.inr t))^(j:ℕ))=Q j
    rw [hn.2 j]
    simp [W,X,tail,Fintype.sum_bool]
    ring
/-- Exact positive integer-count realization of a convergent target with
arbitrary deficit below the top even budget. -/
theorem public_many_central_completion (p:ℝ) (hp:0<p) (hp1:p<1)
    (s:ℕ) (hs:0<s) (b:ℝ) (hb:b<(s.factorial:ℝ)*(p*(1-p))^s)
    (Q:ℕ→Fin (2*s+2)→ℝ)
    (L:∀ j,Tendsto (fun n=>Q n j) atTop
      (𝓝 ((Real.sqrt (p*(1-p)))^(j:ℕ)*(hermiteWalk (s+1) (j:ℕ) 0:ℝ)-
        (if (j:ℕ)=2*s then b else 0)))):
    ∃ (x:SignedCenter s⊕Bool→ℝ) (a:ℕ→SignedCenter s⊕Bool→ℝ),
      ∀ᶠ n:ℕ in atTop,(∀ i,0<a n i)∧
        ∀ j:Fin (2*s+2),∑ i,a n i*
          (biasedGridNode p n (Real.sqrt (n:ℝ)*x i)/Real.sqrt (n:ℝ))^(j:ℕ)=Q n j:=by
  obtain ⟨x,w,e,ei,wp,M⟩:=public_many_central_nodes s hs (p*(1-p)) b
    (mul_pos hp (sub_pos.mpr hp1)) hb
  obtain ⟨a,_,A⟩:=positive_spanning_moment_perturbation e
    (fun n i=>biasedGridNode p n (Real.sqrt (n:ℝ)*x i)/Real.sqrt (n:ℝ)) x Q
    (fun j=> (Real.sqrt (p*(1-p)))^(j:ℕ)*(hermiteWalk (s+1) (j:ℕ) 0:ℝ)-
        (if (j:ℕ)=2*s then b else 0)) w
    (fun i=>biased_central_normalized_limit p _ hp hp1) ei L wp M
  exact ⟨x,a,A⟩
#print axioms public_many_central_completion
#print axioms public_many_remote_pair_limit
#print axioms public_many_central_nodes
end
end DecisionDispatch
