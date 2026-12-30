import MathProofs.DecisionStoppingGrandFiniteOperationalFinal
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset DecisionStoppingTiming.Horizon
variable {S X A:Type} [Fintype S] [Nonempty S] [DecidableEq S] [Fintype X]
def deadlineReveal (sig:ℕ→X→Option S) (m:ℕ) (x:X):ℕ:=
  Nat.find (show ∃ k,k=m ∨ sig k x≠none from ⟨m,Or.inl rfl⟩)
theorem deadlineReveal_spec (sig:ℕ→X→Option S) (m:ℕ) (x:X):
    deadlineReveal sig m x=m ∨ sig (deadlineReveal sig m x) x≠none:=by
  unfold deadlineReveal
  exact Nat.find_spec (show ∃ k,k=m ∨ sig k x≠none from ⟨m,Or.inl rfl⟩)
theorem deadlineReveal_bound (sig:ℕ→X→Option S) (m:ℕ) (x:X):
    deadlineReveal sig m x ≤ m := by
  unfold deadlineReveal
  exact Nat.find_min' (show ∃ k,k=m ∨ sig k x≠none from ⟨m,Or.inl rfl⟩) (Or.inl rfl)
theorem deadlineReveal_le (sig:ℕ→X→Option S) (m k:ℕ) (x:X):
    deadlineReveal sig m x≤k ↔ m≤k ∨ ∃ i≤k,sig i x≠none:=by
  constructor
  · intro h
    rcases deadlineReveal_spec sig m x with E|E
    · exact Or.inl (E ▸ h)
    · exact Or.inr ⟨_,h,E⟩
  · rintro (h|⟨i,hi,hs⟩)
    · exact (deadlineReveal_bound sig m x).trans h
    · exact (show deadlineReveal sig m x ≤ i from Nat.find_min' (show ∃ k,k=m ∨ sig k x≠none from ⟨m,Or.inl rfl⟩) (Or.inr hs)).trans hi
theorem deadlineReveal_adapted (sig:ℕ→X→Option S) (m k:ℕ) (x y:X)
    (H:∀ i≤k,sig i x=sig i y):deadlineReveal sig m x≤k ↔ deadlineReveal sig m y≤k:=by
  rw [deadlineReveal_le,deadlineReveal_le]
  constructor <;> rintro (h|⟨i,hi,hs⟩)
  · exact Or.inl h
  · exact Or.inr ⟨i,hi,by rw [←H i hi];exact hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨i,hi,by rw [H i hi];exact hs⟩
theorem deadlineReveal_eq_adapted (sig:ℕ→X→Option S) (m k:ℕ) (x y:X)
    (H:∀ i≤k,sig i x=sig i y):deadlineReveal sig m x=k ↔ deadlineReveal sig m y=k:=by
  have E:=deadlineReveal_adapted sig m k x y H
  cases k with
  | zero => simpa using E
  | succ k =>
    have D:=deadlineReveal_adapted sig m k x y (fun i hi=>H i (hi.trans (Nat.le_succ k)))
    omega

theorem erasure_positive_points (prior:S→ℝ) (r:ℕ→ℝ) (μ:X→ℝ)
    (P:∀ x,0≤μ x) (Mass:∑ x,μ x=1) (sig:ℕ→X→Option S) (truth:X→S)
    (J:PriorErasureJoint prior r μ sig truth) (m:ℕ) (R:r m=1):
    ∀ x,0<μ x→sig m x≠none ∧ ∀ k t,sig k x=some t→truth x=t:=by
  obtain ⟨_,H⟩:=prior_erasure_restrict prior r μ P Mass sig truth J
  obtain ⟨term,cor⟩:=prior_erasure_support prior r m (fun x:{x:X//0<μ x}=>μ x.val)
    (fun x=>x.property) (fun k x=>sig k x.val) (fun x=>truth x.val) H R
  intro x hx
  exact ⟨term ⟨x,hx⟩,fun k t=>cor k ⟨x,hx⟩ t⟩
theorem erasure_reveal_all (prior:S→ℝ) (PT:∑ s,prior s=1) (r:ℕ→ℝ) (μ:X→ℝ)
    (P:∀ x,0≤μ x) (Mass:∑ x,μ x=1) (sig:ℕ→X→Option S) (truth:X→S)
    (J:PriorErasureJoint prior r μ sig truth) (m:ℕ) (R:r m=1) (k:ℕ):
    (∑ x,if sig k x≠none then μ x else 0)=r k:=by
  obtain ⟨_,H⟩:=prior_erasure_restrict prior r μ P Mass sig truth J
  rw [←positive_support_sum μ (fun x=>if sig k x≠none then μ x else 0) P (fun x hx=>by simp [hx])]
  exact prior_erasure_reveal prior PT r m _ (fun x=>x.property) _ _ H R k

theorem deadlineReveal_cost (prior:S→ℝ) (PT:∑ s,prior s=1)
    (L:ℝ) (LP:0<L) (c:ℕ→ℝ) (n m:ℕ) (mn:m≤n) (C0:c 0=0)
    (CM:∀ k,c k≤c (k+1)) (U:c m≤L) (Cut:∀ k,m<k→k≤n→L≤c k)
    (μ:X→ℝ) (P:∀ x,0≤μ x) (Mass:∑ x,μ x=1) (sig:ℕ→X→Option S) (truth:X→S)
    (J:PriorErasureJoint prior (revealCurve (fun j=>c j/L) m) μ sig truth):
    c m-(∑ x,μ x*c (deadlineReveal sig m x))≥
      ∑ k∈range n,max 0 (1-c (k+1)/L)*(c (k+1)-c k):=by
  let τ:=deadlineReveal sig m
  let p (k:ℕ):ℝ:=∑ x,if τ x=k then μ x else 0
  have T:=first_reveal_total μ τ m (deadlineReveal_bound sig m) Mass
  have F:∀ k,k < m →1-c m/L+c k/L≤partialMass p k:=by
    intro k K
    have B:=first_reveal_cdf μ P τ (fun k x=>sig k x≠none)
      (fun k x Q=>(deadlineReveal_le sig m k x).2 (Or.inr ⟨k,le_rfl,Q⟩)) k
    rw [erasure_reveal_all prior PT _ μ P Mass sig truth J m (revealCurve_terminal _ _) k] at B
    simpa [p,revealCurve,min_eq_left K.le] using B
  have G:=cap_erasure_premium L LP c p n m mn C0 CM U Cut T F
  have E:(∑ k∈range (m+1),c k*p k)=∑ x,μ x*c (τ x):=by
    unfold p
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp only [mul_ite,mul_zero,mul_comm]
    rw [sum_ite_eq (range (m+1)) (τ x)]
    simp [mem_range,Nat.lt_succ_of_le (deadlineReveal_bound sig m x),τ,mul_comm]
  rw [E] at G
  linarith

theorem common_reveal_guarantee (prior:S→ℝ) (PT:∑ s,prior s=1)
    (L:ℝ) (LP:0<L) (c:ℕ→ℝ) (n m:ℕ) (mn:m≤n) (C0:c 0=0)
    (CM:∀ k,c k≤c (k+1)) (U:c m≤L) (Cut:∀ k,m<k→k≤n→L≤c k)
    (μ:X→ℝ) (P:∀ x,0≤μ x) (Mass:∑ x,μ x=1) (sig:ℕ→X→Option S) (truth:X→S)
    (J:PriorErasureJoint prior (revealCurve (fun j=>c j/L) m) μ sig truth)
    (u:S→A→ℝ) (M:S→ℝ) (oracle:S→A) (a0:A) (OR:∀ s,u s (oracle s)=M s):
    (∑ x,μ x*(u (truth x) ((sig (deadlineReveal sig m x) x).elim a0 oracle)-c (deadlineReveal sig m x)))≥
      (∑ s,prior s*M s)-c m+∑ k∈range n,max 0 (1-c (k+1)/L)*(c (k+1)-c k):=by
  let τ:=deadlineReveal sig m
  have E:(∑ x,μ x*u (truth x) ((sig (τ x) x).elim a0 oracle))=∑ s,prior s*M s:=by
    rw [←prior_erasure_oracle_expectation prior _ μ sig truth J 0 M]
    apply sum_congr rfl
    intro x _
    by_cases h:μ x=0
    · simp [h]
    have pos:0<μ x:=lt_of_le_of_ne (P x) (Ne.symm h)
    obtain ⟨term,cor⟩:=erasure_positive_points prior _ μ P Mass sig truth J m (revealCurve_terminal _ _) x pos
    have N:sig (τ x) x≠none:=by
      rcases deadlineReveal_spec sig m x with H|H
      · simpa [τ,H] using term
      · exact H
    cases H:sig (τ x) x with
    | none=>exact (N H).elim
    | some t=> simp [←cor _ _ H,OR]
  simp_rw [mul_sub,sum_sub_distrib]
  change (∑ x,μ x*u (truth x) ((sig (τ x) x).elim a0 oracle))-(∑ x,μ x*c (τ x))≥_
  rw [E]
  have C:=deadlineReveal_cost prior PT L LP c n m mn C0 CM U Cut μ P Mass sig truth J
  change c m-(∑ x,μ x*c (τ x))≥_ at C
  simp_rw [mul_sub,sum_sub_distrib] at C
  linarith
#print axioms deadlineReveal_adapted
#print axioms deadlineReveal_eq_adapted
#print axioms erasure_positive_points
#print axioms erasure_reveal_all
#print axioms deadlineReveal_cost
#print axioms common_reveal_guarantee
end
end DecisionStoppingGeneralPayoff
