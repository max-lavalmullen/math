import MathProofs.DecisionStoppingCompatibilityBenchmark
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset DecisionStoppingTiming.Horizon
variable {S Ω:Type} [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Ω]

theorem scaled_cutoff (c:ℕ→ℝ) (n:ℕ) (C0:c 0=0) (CM:∀ k,c k≤c (k+1))
    (HC:2≤Fintype.card S):
    ∃ m, m≤n ∧ (∀ k,k ≤ m → c k≤stateCap S) ∧
       (∀ k,m < k → k ≤ n → stateCap S≤c k):=by
  obtain ⟨P,_⟩:=stateCap_bounds (S:=S) HC
  obtain ⟨m,M,U,Cut⟩:=cost_cutoff (fun k=>c k/stateCap S) n (by simp [C0])
    (fun k=>div_le_div_of_nonneg_right (CM k) P.le)
  exact ⟨m,M,fun k K=>(div_le_iff₀ P).mp (U k K) |>.trans_eq (one_mul _),
    fun k K Kn=>by simpa using (le_div_iff₀ P).mp (Cut k K Kn)⟩

theorem scaled_nested_valid (c:ℕ→ℝ) (m:ℕ) (C0:c 0=0) (CM:Monotone c)
    (HC:2≤Fintype.card S) (U:c m≤stateCap S):
    let r:=revealCurve (fun j=>c j/stateCap S) m
    (∀ x:S×Fin (m+1),0 ≤ multiNestedMass r m x) ∧
    (∑ x:S×Fin (m+1),multiNestedMass r m x)=1 ∧
    MultiErasureJoint r (multiNestedMass (S:=S) r m) (multiNestedSignal m) (fun x=>x.1):=by
  obtain ⟨P,_⟩:=stateCap_bounds (S:=S) HC
  let d (k:ℕ):ℝ:=c k/stateCap S
  let r:=revealCurve d m
  have D0:d 0=0:=by simp [d,C0]
  have DM:Monotone d:=fun i j H=>div_le_div_of_nonneg_right (CM H) P.le
  have DU:d m≤1:=(div_le_iff₀ P).2 (by simpa using U)
  have R:r m=1:=revealCurve_terminal d m
  have C:∀ k,r (min k m)=r k:=by intro k;unfold r revealCurve;rw [min_assoc,min_self]
  have RM:Monotone r:=by intro i j H;unfold r revealCurve;exact add_le_add_left (DM (min_le_min_right m H)) _
  exact ⟨fun x=>multi_nested_nonneg r m (revealCurve_bounds d m D0 DM DU 0).1 RM x,
    multi_nested_total r m R,multi_nested_joint r m R C⟩

theorem scaled_nested_fixed_date_upper (c:ℕ→ℝ) (m k:ℕ) (C0:c 0=0) (CM:Monotone c)
    (HC:2≤Fintype.card S) (U:c m≤stateCap S)
    (prob:(S×Fin (m+1))→S→ℝ) (PN:∀ x s,0≤prob x s) (PT:∀ x,∑ s,prob x s=1)
    (NA:∀ x y,(∀ i≤k,multiNestedSignal m i x=multiNestedSignal m i y)→prob x=prob y):
    let r:=revealCurve (fun j=>c j/stateCap S) m
    (∑ x:S×Fin (m+1),multiNestedMass r m x*prob x x.1)-c k≤1-c m:=by
  obtain ⟨P,_⟩:=stateCap_bounds (S:=S) HC
  let d (k:ℕ):ℝ:=c k/stateCap S
  let r:=revealCurve d m
  have D0:d 0=0:=by simp [d,C0]
  have DM:Monotone d:=fun i j H=>div_le_div_of_nonneg_right (CM H) P.le
  have DU:d m≤1:=(div_le_iff₀ P).2 (by simpa using U)
  have R:r m=1:=revealCurve_terminal d m
  have C:∀ k,r (min k m)=r k:=by intro k;unfold r revealCurve;rw [min_assoc,min_self]
  have RM:Monotone r:=by intro i j H;unfold r revealCurve;exact add_le_add_left (DM (min_le_min_right m H)) _
  have H:=nested_prefix_accuracy_upper r m k R C (revealCurve_bounds d m D0 DM DU 0).1 RM prob PN PT NA
  have B: r k+(1-r k)/(Fintype.card S:ℝ)-c k≤1-c m:=(scaled_erasure_benchmark c m k C0 CM HC).1
  change (∑ x:S×Fin (m+1),multiNestedMass r m x*prob x x.1)-c k≤1-c m
  linarith

/-- The robust fixed-date benchmark is exactly 1-c_m. Date zero suffices,
under every coupling, and the nested coupling bounds every other date. -/
theorem scaled_fixed_zero_attainment (c:ℕ→ℝ) (m:ℕ) (C0:c 0=0) (CM:Monotone c)
    (HC:2≤Fintype.card S) (μ:Ω→ℝ) (P:∀ x,0≤μ x) (Mass:∑ x,μ x=1)
    (sig:ℕ→Ω→Option S) (truth:Ω→S)
    (J:MultiErasureJoint (revealCurve (fun j=>c j/stateCap S) m) μ sig truth):
    (∑ x,μ x*eraseGuess (sig 0 x) (truth x))-c 0=1-c m:=by
  rw [erase_guess_accuracy_all_laws _ m μ P Mass sig truth J (revealCurve_terminal _ m)]
  exact (scaled_erasure_benchmark c m 0 C0 CM HC).2 (Nat.zero_le m)

/-- Extend the first reveal policy to any nonnegative finite law by
restricting to its positive support. The rule is the same first-reveal
functional in every law, not a different distribution-dependent policy. -/
theorem scaled_erasure_sharp_all_laws (c:ℕ→ℝ) (n m:ℕ) (M:m≤n)
    (C0:c 0=0) (CM:∀ k,c k≤c (k+1)) (HC:2≤Fintype.card S)
    (U:c m≤stateCap S) (Cut:∀ k,m < k → k ≤ n → stateCap S≤c k)
    (μ:Ω→ℝ) (P:∀ x,0≤μ x) (Mass:∑ x,μ x=1)
    (sig:ℕ→Ω→Option S) (truth:Ω→S)
    (J:MultiErasureJoint (revealCurve (fun j=>c j/stateCap S) m) μ sig truth):
    let Ω' := {x:Ω // 0<μ x}
    ∃ τ:Ω'→ℕ,(∀ x,τ x ≤ m) ∧
      (∀ k x y,(∀ i ≤ k,sig i x.val=sig i y.val)→(τ x ≤ k ↔ τ y ≤ k)) ∧
      (∀ x,sig (τ x) x.val=some (truth x.val)) ∧
      1-(∑ k∈range (m+1),c k*(∑ x:Ω',if τ x=k then μ x.val else 0))-(1-c m)≥
        ∑ k∈range n,max 0 (1-c (k+1)/stateCap S)*(c (k+1)-c k):=by
  obtain ⟨T,K⟩:=multi_erasure_restrict _ μ P Mass sig truth J
  exact multi_erasure_first_reveal c n m M C0 CM HC U Cut _ (fun x=>x.property) T _ _ K

#print axioms scaled_cutoff
#print axioms scaled_nested_valid
#print axioms scaled_nested_fixed_date_upper
#print axioms scaled_fixed_zero_attainment
#print axioms scaled_erasure_sharp_all_laws
end
end DecisionStoppingGeneralPayoff
