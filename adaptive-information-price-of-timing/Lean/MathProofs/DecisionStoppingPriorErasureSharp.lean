import MathProofs.DecisionStoppingPriorErasurePayoff
import MathProofs.DecisionStoppingPayoffCapAttainment
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset DecisionStoppingTiming.Horizon
variable {S Ω A:Type} [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Ω] [Fintype A]
theorem cap_cutoff (L:ℝ) (P:0 < L) (c:ℕ → ℝ) (n:ℕ) (C0:c 0=0) (CM:∀ k,c k ≤ c (k+1)):
    ∃ m,m ≤ n ∧ (∀ k,k ≤ m → c k ≤ L) ∧ (∀ k,m < k → k ≤ n → L ≤ c k):=by
  obtain ⟨m,M,U,Cut⟩:=cost_cutoff (fun k=>c k/L) n (by simp [C0])
    (fun k=>div_le_div_of_nonneg_right (CM k) P.le)
  exact ⟨m,M,fun k K=>(div_le_iff₀ P).mp (U k K) |>.trans_eq (one_mul _),
    fun k K Kn=>by simpa using (le_div_iff₀ P).mp (Cut k K Kn)⟩

theorem cap_curve_net (L F:ℝ) (P:0 < L) (c:ℕ → ℝ) (m k:ℕ) (CM:Monotone c):
    let r:=revealCurve (fun j=>c j/L) m
    F-L*(1-r k)-c k ≤ F-c m ∧ (k ≤ m → F-L*(1-r k)-c k=F-c m):=by
  dsimp [revealCurve]
  have Q:L*(1-(1-c m/L+c (min k m)/L))=c m-c (min k m):=by field_simp;ring
  rw [Q]
  exact ⟨by linarith [CM (min_le_left k m)],fun H=>by rw [min_eq_left H];ring⟩

theorem cap_nested_valid (prior:S → ℝ) (PN:∀ s,0 ≤ prior s) (PT:∑ s,prior s=1)
    (L:ℝ) (P:0 < L) (c:ℕ → ℝ) (m:ℕ) (C0:c 0=0) (CM:Monotone c) (U:c m ≤ L):
    let r:=revealCurve (fun j=>c j/L) m
    (∀ x:S×Fin (m+1),0 ≤ priorNestedMass prior r m x) ∧
      (∑ x:S×Fin (m+1),priorNestedMass prior r m x)=1 ∧
      PriorErasureJoint prior r (priorNestedMass prior r m) (multiNestedSignal m) (fun x=>x.1):=by
  let d (k:ℕ):ℝ:=c k/L
  let r:=revealCurve d m
  have D0:d 0=0:=by simp [d,C0]
  have DM:Monotone d:=fun i j H=>div_le_div_of_nonneg_right (CM H) P.le
  have DU:d m ≤ 1:=(div_le_iff₀ P).2 (by simpa using U)
  have R:r m=1:=revealCurve_terminal d m
  have C:∀ k,r (min k m)=r k:=by intro k;unfold r revealCurve;rw [min_assoc,min_self]
  have RM:Monotone r:=by intro i j H;unfold r revealCurve;exact add_le_add_left (DM (min_le_min_right m H)) _
  exact ⟨fun x=>prior_nested_nonneg prior r m PN (revealCurve_bounds d m D0 DM DU 0).1 RM x,
    prior_nested_total prior PT r m R,prior_nested_joint prior r m R C⟩

theorem cap_nested_date_upper (prior:S → ℝ) (PN:∀ s,0 ≤ prior s)
    (L:ℝ) (P:0 < L) (c:ℕ → ℝ) (m k:ℕ) (C0:c 0=0) (CM:Monotone c) (U:c m ≤ L)
    (u:S → A → ℝ) (M:S → ℝ) (UM:∀ s a,u s a ≤ M s)
    (BL:∀ a,∑ s,prior s*u s a≤(∑ s,prior s*M s)-L)
    (prob:(S×Fin (m+1)) → A → ℝ) (WN:∀ x a,0 ≤ prob x a) (WT:∀ x,∑ a,prob x a=1)
    (NA:∀ x y,(∀ i ≤ k,multiNestedSignal m i x=multiNestedSignal m i y) → prob x=prob y):
    let r:=revealCurve (fun j=>c j/L) m
    (∑ x:S×Fin (m+1),priorNestedMass prior r m x*(∑ a,prob x a*u x.1 a))-c k≤
       (∑ s,prior s*M s)-c m:=by
  let d (k:ℕ):ℝ:=c k/L
  let r:=revealCurve d m
  have D0:d 0=0:=by simp [d,C0]
  have DM:Monotone d:=fun i j H=>div_le_div_of_nonneg_right (CM H) P.le
  have DU:d m ≤ 1:=(div_le_iff₀ P).2 (by simpa using U)
  have R:r m=1:=revealCurve_terminal d m
  have C:∀ k,r (min k m)=r k:=by intro k;unfold r revealCurve;rw [min_assoc,min_self]
  have RM:Monotone r:=by intro i j H;unfold r revealCurve;exact add_le_add_left (DM (min_le_min_right m H)) _
  have T:=prior_nested_payoff_upper prior PN r m k R C (revealCurve_bounds d m D0 DM DU 0).1 RM u M L UM BL prob WN WT NA
  exact (sub_le_sub_right T _).trans (cap_curve_net L _ P c m k CM).1

theorem cap_fixed_date_zero (prior:S → ℝ) (L:ℝ) (P:0 < L) (c:ℕ → ℝ) (m:ℕ)
    (C0:c 0=0) (CM:Monotone c) (μ:Ω → ℝ) (sig:ℕ → Ω → Option S) (truth:Ω → S)
    (J:PriorErasureJoint prior (revealCurve (fun j=>c j/L) m) μ sig truth)
    (u:S → A → ℝ) (M:S → ℝ) (oracle:S → A) (a0:A)
    (OR:∀ s,u s (oracle s)=M s)
    (B:∑ s,prior s*u s a0=(∑ s,prior s*M s)-L):
    (∑ x,μ x*u (truth x) ((sig 0 x).elim a0 oracle))-c 0=(∑ s,prior s*M s)-c m:=by
  rw [prior_erasure_guess_payoff prior _ μ sig truth J 0 u M oracle a0 L OR B]
  exact (cap_curve_net L _ P c m 0 CM).2 (Nat.zero_le _)

/-- Positive-support first revelation attains the full oracle payoff.
The guarantee below is uniform over all couplings with the same marginals. -/
theorem cap_erasure_sharp_all_laws (prior:S → ℝ) (PT:∑ s,prior s=1)
    (L:ℝ) (LP:0 < L) (c:ℕ → ℝ) (n m:ℕ) (N:m ≤ n) (C0:c 0=0)
    (CM:∀ k,c k ≤ c (k+1)) (U:c m ≤ L) (Cut:∀ k,m < k → k ≤ n → L ≤ c k)
    (μ:Ω → ℝ) (P:∀ x,0 ≤ μ x) (Mass:∑ x,μ x=1) (sig:ℕ → Ω → Option S) (truth:Ω → S)
    (J:PriorErasureJoint prior (revealCurve (fun j=>c j/L) m) μ sig truth)
    (u:S → A → ℝ) (M:S → ℝ) (oracle:S → A) (OR:∀ s,u s (oracle s)=M s):
    let Ω' := {x:Ω // 0 < μ x}
    ∃ τ:Ω' → ℕ,(∀ x,τ x ≤ m) ∧
      (∀ k x y,(∀ i ≤ k,sig i x.val=sig i y.val) → (τ x ≤ k ↔ τ y ≤ k)) ∧
      (∀ x,sig (τ x) x.val=some (truth x.val)) ∧
      (∑ x:Ω',μ x.val*u (truth x.val) (oracle (truth x.val)))=
       (∑ s,prior s*M s) ∧
      (∑ x:Ω',μ x.val*u (truth x.val) (oracle (truth x.val)))-
      (∑ k∈range (m+1),c k*(∑ x:Ω',if τ x=k then μ x.val else 0))-
      ((∑ s,prior s*M s)-c m)≥∑ k∈range n,max 0 (1-c (k+1)/L)*(c (k+1)-c k):=by
  obtain ⟨T,K⟩:=prior_erasure_restrict prior _ μ P Mass sig truth J
  obtain ⟨τ,Hτ,NA,Cor,B⟩:=prior_erasure_first_reveal prior PT L LP c n m N C0 CM U Cut _
    (fun x=>x.property) T _ _ K
  have E:(∑ x:{x:Ω // 0 < μ x},μ x.val*u (truth x.val) (oracle (truth x.val)))=∑ s,prior s*M s:=by
    simp_rw [OR]
    exact prior_erasure_oracle_expectation prior _ _ _ _ K 0 M
  refine ⟨τ,Hτ,NA,Cor,E,?_⟩
  rw [E]
  linarith
#print axioms cap_cutoff
#print axioms cap_curve_net
#print axioms cap_nested_valid
#print axioms cap_nested_date_upper
#print axioms cap_fixed_date_zero
#print axioms cap_erasure_sharp_all_laws
end
end DecisionStoppingGeneralPayoff
