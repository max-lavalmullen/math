import Mathlib
namespace DecisionDispatch
open Set
noncomputable section
/-- Coordinate expansion of a real continuous linear functional on two
moments (signed odd moment, nonnegative even moment). -/
theorem persuasion_pair_linear (f:ℝ×ℝ →L[ℝ] ℝ) (x:ℝ×ℝ):
    f x=f (1,0)*x.1+f (0,1)*x.2:=by
  have E:x=x.1 • ((1,0):ℝ×ℝ)+x.2 • ((0,1):ℝ×ℝ):=by ext <;> simp
  conv_lhs => rw [E]
  rw [map_add,map_smul,map_smul]
  simp [smul_eq_mul,mul_comm]

/-- The wedge below a balanced budget is closed and convex. -/
def persuasionWedge (p q B:ℝ):Set (ℝ×ℝ):=
  {x | x.2+x.1/p≤B ∧ x.2-x.1/q≤B}

theorem persuasion_wedge_convex_closed (p q B:ℝ):
    Convex ℝ (persuasionWedge p q B) ∧ IsClosed (persuasionWedge p q B):=by
  constructor
  · intro x hx y hy a b an bn sum
    change x.2+x.1/p≤B ∧ x.2-x.1/q≤B at hx
    change y.2+y.1/p≤B ∧ y.2-y.1/q≤B at hy
    change (a*x.2+b*y.2)+(a*x.1+b*y.1)/p≤B ∧
      (a*x.2+b*y.2)-(a*x.1+b*y.1)/q≤B
    constructor
    · have A:=mul_le_mul_of_nonneg_left hx.1 an
      have C:=mul_le_mul_of_nonneg_left hy.1 bn
      have E:(a*x.1+b*y.1)/p=a*(x.1/p)+b*(y.1/p):=by ring
      rw [E];nlinarith [congrArg (fun t:ℝ=>t*B) sum]
    · have A:=mul_le_mul_of_nonneg_left hx.2 an
      have C:=mul_le_mul_of_nonneg_left hy.2 bn
      have E:(a*x.1+b*y.1)/q=a*(x.1/q)+b*(y.1/q):=by ring
      rw [E];nlinarith [congrArg (fun t:ℝ=>t*B) sum]
  · unfold persuasionWedge
    exact (isClosed_le (f:=fun x:ℝ×ℝ=>x.2+x.1/p) (by fun_prop) continuous_const).inter (isClosed_le (f:=fun x:ℝ×ℝ=>x.2-x.1/q) (by fun_prop) continuous_const)

/-- Exact strong price separation for every compact convex collection of
feasible even/odd moments. If a target budget is infeasible there is a
single signed price in the endpoint interval strictly certifying it. -/
theorem persuasion_signed_price_separation (p q B:ℝ) (hp:0 < p) (hq:0 < q)
    (K:Set (ℝ×ℝ)) (KC:Convex ℝ K) (KK:IsCompact K) (KN:K.Nonempty)
    (bad:Disjoint (persuasionWedge p q B) K):
    ∃ d:ℝ, -1/q≤d ∧ d≤1/p ∧ ∀ x∈K,B<x.2+d*x.1:=by
  obtain ⟨Wc,Wk⟩:=persuasion_wedge_convex_closed p q B
  obtain ⟨f,u,v,low,uv,high⟩:=geometric_hahn_banach_closed_compact Wc Wk KC KK bad
  let a:=f (0,1)
  let h:=f (1,0)
  have expansion (x:ℝ×ℝ):f x=h*x.1+a*x.2:=persuasion_pair_linear f x
  have base: (0,B)∈persuasionWedge p q B:=by simp [persuasionWedge]
  have U:a*B<u:=by simpa [expansion] using low (0,B) base
  have ray1 (t:ℝ) (tn:0≤t):(t,B-t/p)∈persuasionWedge p q B:=by
    change (B-t/p)+t/p≤B ∧ (B-t/p)-t/q≤B
    constructor
    · ring_nf;exact le_rfl
    · linarith [div_nonneg tn hp.le,div_nonneg tn hq.le]
  have ray2 (t:ℝ) (tn:0≤t):(-t,B-t/q)∈persuasionWedge p q B:=by
    change (B-t/q)+(-t)/p≤B ∧ (B-t/q)-(-t)/q≤B
    rw [neg_div,neg_div]
    constructor
    · linarith [div_nonneg tn hp.le,div_nonneg tn hq.le]
    · ring_nf;exact le_rfl
  have H1:h≤a/p:=by
    by_contra! hc
    let t:ℝ:=(u-a*B)/(h-a/p)+1
    have t0:0≤t:=by unfold t;exact add_nonneg (div_nonneg (sub_nonneg.mpr U.le) (sub_nonneg.mpr hc.le)) zero_le_one
    have R:=low (t,B-t/p) (ray1 t t0)
    rw [expansion] at R
    have E:t*(h-a/p)=u-a*B+(h-a/p):=by
      unfold t;rw [add_mul,div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hc)),one_mul]
    have Q:h*t+a*(B-t/p)=t*(h-a/p)+a*B:=by ring
    change h*t+a*(B-t/p)<u at R
    rw [Q,E] at R;linarith
  have H2: -a/q≤h:=by
    by_contra! hc
    let t:ℝ:=(u-a*B)/(-h-a/q)+1
    have P:0< -h-a/q:=by rw [neg_div] at hc;linarith
    have t0:0≤t:=by unfold t;have N:0<u-a*B:=sub_pos.mpr U;positivity
    have R:=low (-t,B-t/q) (ray2 t t0)
    rw [expansion] at R
    have E:t*(-h-a/q)=u-a*B+(-h-a/q):=by
      unfold t;rw [add_mul,div_mul_cancel₀ _ P.ne',one_mul]
    have Q:h*(-t)+a*(B-t/q)=t*(-h-a/q)+a*B:=by ring
    change h*(-t)+a*(B-t/q)<u at R
    rw [Q,E] at R;linarith
  have a0:0≤a:=by
    by_contra! H
    have A:a/p<0:=div_neg_of_neg_of_pos H hp
    have C:0< -a/q:=div_pos (neg_pos.mpr H) hq
    linarith
  have ap:0 < a:=by
    by_contra! H
    have A:a=0:=le_antisymm H a0
    have H0:h=0:=by simp [A] at H1 H2;linarith
    obtain ⟨x,hx⟩:=KN
    have V:=high x hx
    rw [expansion,A,H0,zero_mul,zero_mul,add_zero] at V
    rw [A,zero_mul] at U
    linarith
  refine ⟨h/a,?_,?_,?_⟩
  · apply (le_div_iff₀ ap).mpr
    calc
      _= -a/q:=by ring
      _≤h:=H2
  · apply (div_le_iff₀ ap).mpr
    calc
      h≤a/p:=H1
      _=(1/p)*a:=by ring
  · intro x hx
    have V:=high x hx
    rw [expansion] at V
    have T:a*B<h*x.1+a*x.2:=by linarith
    apply (lt_of_mul_lt_mul_left _ ap.le)
    convert T using 1
    field_simp [ap.ne'] <;> ring
#print axioms persuasion_pair_linear
#print axioms persuasion_wedge_convex_closed
#print axioms persuasion_signed_price_separation
end
end DecisionDispatch
