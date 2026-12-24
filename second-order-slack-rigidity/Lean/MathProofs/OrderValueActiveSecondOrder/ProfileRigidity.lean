import MathProofs.OrderValueActiveSecondOrder.Crossing
import MathProofs.OrderValueActiveSecondOrder.CrossingRigidity
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section

/-- Every near-optimal profile with sufficiently large horizon has a first
crossing and satisfies the finite quantitative localization estimate. -/
theorem profile_crossing_rigidity (g v:ℕ→ℝ)(x R H C z b δ K:ℝ)(m:ℕ)(hm:1≤m)
    (hx:0≤x)(hR:0<R)(base:5/2*x≤C)(hz:0<z)(hz2:z^2=(m:ℝ))(hb:b^2=2/5)
    (hK:0<K)(hδK:δ≤K)(large:K<z/5)
    (hδ:z*(2/5-(m:ℝ)*(1-H/R))≤δ)
    (gc:∀ r:ℕ,1≤r → r≤m → g r≤x)(gv:∀ r:ℕ,1≤r → r≤m → g r≤v r)
    (vn:∀ r:ℕ,1≤r → r≤m → 0≤v r)
    (rank:∀ r s:ℕ,1≤r → r≤s → s≤m → (s:ℝ)*v r≤(r:ℝ)*v s)
    (D:((m:ℝ)+1)*((m:ℝ)+2)*(R-H)=∑ j∈range m,g (j+1))
    (E:((m:ℝ)+1)*((m:ℝ)+2)*(R-C)=∑ j∈range m,v (j+1)):
    0<x ∧ ∃ t:ℕ, 1≤t ∧ t≤m ∧ x≤v t ∧ (∀ r:ℕ,1≤r → r<t → v r<x) ∧
      0<δ ∧ 1/(90*K)≤(t:ℝ)/z ∧ (t:ℝ)/z≤36*K ∧
      ((t:ℝ)/z-b)^2≤72*K*(δ*((5/2)*(((m:ℝ)+1)*((m:ℝ)+2))/(m:ℝ)^2+90*K/z)-b):=by

  let n:ℝ:=m
  let N:ℝ:=(n+1)*(n+2)
  have n1:1≤n:=by dsimp [n];exact_mod_cast hm
  have n0:0<n:=by linarith
  have N0:0<N:=by dsimp [N];positivity
  change N*(R-H)=_ at D
  change N*(R-C)=_ at E
  have enon:0≤∑ j∈range m,v (j+1):=by
    apply sum_nonneg;intro j hj;exact vn _ (by omega) (by have J:=mem_range.mp hj;omega)
  have RC:C≤R:=by
    have Q:0≤N*(R-C):=E.symm ▸ enon
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right Q N0)
  have ratio:n*(1-H/R)=n*((N*(R-H))/(N*R)):=by field_simp <;> ring
  rcases eq_or_lt_of_le hx with hx0|xp
  · have F0:(∑ j∈range m,g (j+1))≤0:=by
      calc
        _≤∑ j∈range m,x:=sum_le_sum (fun j hj=>gc _ (by omega) (by have J:=mem_range.mp hj;omega))
        _=0:=by simp [←hx0]
    have G:N*(R-H)≤0:=D ▸ F0
    have J:n*((N*(R-H))/(N*R))≤0:=mul_nonpos_of_nonneg_of_nonpos n0.le (div_nonpos_of_nonpos_of_nonneg G (by positivity))
    exfalso
    have I:=mul_le_mul_of_nonneg_left (show 1/5≤2/5-n*(1-H/R) by rw [ratio];linarith only [J]) hz.le
    linarith only [I,hδ,hδK,large]
  · classical
    by_cases h:∃ t:ℕ, 1≤t ∧ t≤m ∧ x≤v t
    · let t:=Nat.find h
      obtain ⟨ht,htm,vt⟩:=Nat.find_spec h
      have htR:1≤(t:ℝ):=by exact_mod_cast ht
      have tR:0<(t:ℝ):=by linarith
      have tmR:(t:ℝ)≤n:=by dsimp [t,n];exact_mod_cast htm
      have pre:∀ r:ℕ,1≤r → r<t → v r<x:=by
        intro r rp rt
        by_contra! hr
        have P:Nat.find h≤r:=Nat.find_min' h ⟨rp,by omega,hr⟩
        omega
      have S:=crossing_rank_sums g v x m t hm ht htm hx gc gv vn rank vt (fun r rp rt=>(pre r rp rt).le)
      let Q:ℝ:=5/2*N+n*(n+1)/(2*(t:ℝ))-((t:ℝ)-1)/2
      let T:ℝ:=n+1-(t:ℝ)/2
      have T0:0≤T:=by dsimp [T];linarith
      have Q0:0<Q:=by
        have I:0≤n*(n+1)/(2*(t:ℝ)):=by positivity
        dsimp [Q,N];nlinarith only [I,sq_nonneg n,n1,tmR]
      have U:N*(R-H)≤x*T:=by
        rw [D];change (∑ j∈range m,g (j+1))≤x*((m:ℝ)+1-(t:ℝ)/2)
        simpa [mul_comm] using S.1
      have L:N*R≥x*Q:=by
        have V:=S.2
        rw [←E] at V
        change x/(t:ℝ)*(n*(n+1)-((t:ℝ)-1)*(t:ℝ))/2≤N*(R-C) at V
        have J:=mul_le_mul_of_nonneg_left base N0.le
        have ID:x/(t:ℝ)*(n*(n+1)-((t:ℝ)-1)*(t:ℝ))/2=x*(n*(n+1)/(2*(t:ℝ))-((t:ℝ)-1)/2):=by field_simp <;> ring
        rw [ID] at V
        dsimp [Q]
        nlinarith only [J,V]
      have compare:n*(1-H/R)≤n*T/Q:=by
        rw [ratio]
        calc
          _≤n*(x*T/(N*R)):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right U (by positivity)) n0.le
          _≤n*(x*T/(x*Q)):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (mul_nonneg hx T0) (by positivity) L) n0.le
          _=_:=by field_simp <;> ring
      have J:z*(2/5-n*T/Q)≤δ:=(mul_le_mul_of_nonneg_left (sub_le_sub_left compare _) hz.le).trans hδ
      have Rig:=crossing_quantitative_rigidity n (t:ℝ) z b δ K n1 htR tmR hz (by exact hz2) hb hK hδK J
      exact ⟨xp,t,ht,htm,vt,pre,Rig⟩
    · have vm:v m≤x:=by
        by_contra! hh
        exact h ⟨m,hm,le_rfl,hh.le⟩
      have S:=no_crossing_rank_sum g v x m hm gv rank vm
      have U:N*(R-H)≤(n+1)*x/2:=by rw [D];exact S
      have L:N*R≥N*(5/2*x):=mul_le_mul_of_nonneg_left (base.trans RC) N0.le
      have compare:n*(1-H/R)≤1/5:=by
        rw [ratio]
        calc
          _≤n*((n+1)*x/2/(N*R)):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right U (by positivity)) n0.le
          _≤n*((n+1)*x/2/(N*(5/2*x))):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) L) n0.le
          _=n/(5*(n+2)):=by dsimp [N];field_simp <;> ring
          _≤1/5:=by apply (div_le_iff₀ (by positivity)).mpr;linarith
      exfalso
      have I:=mul_le_mul_of_nonneg_left (show 1/5≤2/5-n*(1-H/R) by linarith only [compare]) hz.le
      linarith only [I,hδ,hδK,large]

#print axioms profile_crossing_rigidity
end
end HeterogeneousSure
end OrderValue
