import MathProofs.DecisionStoppingGeneralPayoffState
import MathProofs.DecisionStoppingBlackwellCoherent
import MathProofs.DecisionStoppingTimingHorizonErasure
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset DecisionStoppingBlackwell DecisionStoppingTiming.Horizon
variable {S:Type} [Fintype S] [DecidableEq S] [Nonempty S]

def erasureChannel (r:ℝ) (s:S) (x:Option S):ℝ:=
  match x with
  | none=>1-r
  | some t=>if s=t then r else 0

theorem erasure_stochastic (r:ℝ) (R:0≤r ∧ r≤1):
    Stochastic (erasureChannel (S:=S) r):=by
  constructor
  · intro s x;cases x with
    | none=>exact sub_nonneg.mpr R.2
    | some t=>simp only [erasureChannel];split_ifs <;> linarith [R.1]
  · intro s
    rw [Fintype.sum_option]
    simp [erasureChannel]

def erasureGarble (q:ℝ) (x y:Option S):ℝ:=
  match x with
  | none=>if y=none then 1 else 0
  | some s=>erasureChannel q s y

theorem erasure_garble_stochastic (q:ℝ) (Q:0≤q ∧ q≤1):
    Stochastic (erasureGarble (S:=S) q):=by
  constructor
  · intro x y;cases x with
    | none=>unfold erasureGarble;split_ifs <;> norm_num
    | some s=>exact (erasure_stochastic q Q).1 s y
  · intro x;cases x with
    | none=>simp [erasureGarble]
    | some s=>exact (erasure_stochastic q Q).2 s

theorem erasure_compose (r q:ℝ):
    compose (erasureChannel (S:=S) r) (erasureGarble q)=erasureChannel (r*q):=by
  funext s x
  unfold compose
  rw [Fintype.sum_option]
  cases x with
  | none=>
    simp [erasureChannel,erasureGarble,ite_mul]
    ring
  | some t=>
    simp [erasureChannel,erasureGarble,ite_mul]

theorem erasure_dominates (r t:ℝ) (R:0≤r) (T:0≤t ∧ t≤r):
    Dominates (erasureChannel (S:=S) r) (erasureChannel t):=by
  by_cases Z:r=0
  · have E:t=r:=le_antisymm T.2 (by linarith [T.1])
    rw [E]
    exact dominates_refl _
  · have P:0<r:=lt_of_le_of_ne R (Ne.symm Z)
    refine ⟨erasureGarble (t/r),erasure_garble_stochastic _ ⟨div_nonneg T.1 R,(div_le_iff₀ P).2 (by simpa using T.2)⟩,?_⟩
    rw [erasure_compose]
    congr 1
    field_simp

theorem erasure_pair_join (r t:ℝ) (R:0≤r) (T:0≤t ∧ t≤r):
    PairJoin (erasureChannel (S:=S) t) (erasureChannel r) (erasureChannel r):=by
  exact ⟨erasure_dominates r t R T,dominates_refl _,fun _ _ _ _ H=>H⟩
#print axioms erasure_pair_join

/-- Uniform-prior classification accuracy of an erasure experiment. -/
theorem erasure_accuracy (r:ℝ):
    (∑ s:S, r/(Fintype.card S:ℝ))+(1-r)/(Fintype.card S:ℝ)=
      1-stateCap S+stateCap S*r:=by
  have P:(Fintype.card S:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  simp [sum_const,stateCap]
  field_simp
  ring

/-- Scaled cost curve witnessed by a first-reveal CDF; the date at cutoff
has a certain revealing signal, all previous marginal reveal rates are
lower bounds on first-reveal probability. -/
theorem scaled_erasure_premium (c p:ℕ→ℝ) (n m:ℕ) (M:m≤n)
    (C0:c 0=0) (CM:∀ k,c k≤c (k+1)) (HC:2≤Fintype.card S)
    (U:c m≤stateCap S) (Cut:∀ k, m < k → k≤n → stateCap S≤c k)
    (T:partialMass p m=1)
    (F:∀ k, k < m → 1-c m/stateCap S+c k/stateCap S≤partialMass p k):
    1-(∑ k∈range (m+1),c k*p k)-(1-c m)≥
      ∑ k∈range n,max 0 (1-c (k+1)/stateCap S)*(c (k+1)-c k):=by
  obtain ⟨P,_⟩:=stateCap_bounds (S:=S) HC
  let d (k:ℕ):ℝ:=c k/stateCap S
  have D0:d 0=0:=by simp [d,C0]
  have DM:∀ k,d k≤d (k+1):=fun k=>div_le_div_of_nonneg_right (CM k) P.le
  have V:∀ k, k ≤ m → d k ≤ 1:=fun k K=>(div_le_iff₀ P).2 (by simpa using ((monotone_nat_of_le_succ CM) K).trans U)
  have H:=reveal_vector_cost d p m D0 DM V T F
  have E:=vector_truncate d m n M (fun k a b=>(le_div_iff₀ P).2 (by simpa using Cut k a b))
  rw [←E] at H
  have Q:=mul_le_mul_of_nonneg_left H P.le
  unfold costVectorBound at Q
  have A:(stateCap S)*(∑ k∈range (m+1),d k*p k)=∑ k∈range (m+1),c k*p k:=by
    rw [mul_sum];apply sum_congr rfl;intro k _;dsimp [d];field_simp
  have B:(stateCap S)*(∑ k∈range n,max 0 (1-d (k+1))*(d (k+1)-d k))=
      ∑ k∈range n,max 0 (1-c (k+1)/stateCap S)*(c (k+1)-c k):=by
    rw [mul_sum];apply sum_congr rfl;intro k _;dsimp [d];field_simp
  rw [mul_sub,A,B] at Q
  have D:stateCap S*d m=c m:=by dsimp [d];field_simp
  rw [D] at Q
  linarith
#print axioms erasure_dominates
#print axioms erasure_accuracy
#print axioms scaled_erasure_premium
end
end DecisionStoppingGeneralPayoff
