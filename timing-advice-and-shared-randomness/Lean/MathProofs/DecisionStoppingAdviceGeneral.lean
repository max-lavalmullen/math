import MathProofs.DecisionStoppingAdviceSharedExact
namespace DecisionStoppingAdvice
open Finset DecisionStoppingPathwiseTransfer DecisionStoppingObedienceCliff
noncomputable section

theorem shared_value_order (a b : ℝ) (n m : ℕ) (v w : ℝ)
    (L : sharedLower a b n m v) (H : sharedUpper a b n m w) : v ≤ w := by
  obtain ⟨U,I,π,E,D,PN,PS,EN,ES,DN,DS,F⟩ := H
  letI := I
  obtain ⟨k,hk⟩ := L U π E D PN PS EN ES DN DS
  exact hk.trans (F k)

theorem plateau_gain_minimal (r : ℝ) (R : 1 ≤ r) (n m d : ℕ) (MN : m ≤ n) (H : d ≤ n-m)
    (Z0 : 0 ≤ plateauFirst r (m+1) (n+1-d) d)
    (ZG : plateauFirst r (m+1) (n+1-d) d ≤ plateauGain r (m+1) (n+1-d) d) :
    ∀ e ≤ n-m,plateauGain r (m+1) (n+1-d) d ≤ plateauGain r (m+1) (n+1-e) e := by
  intro e he
  have T := shared_value_order r 1 n m _ _ (shared_plateau_lower r R n m e MN he)
      (shared_plateau_upper r R n m d MN H Z0 ZG)
  linarith only [T]

theorem largest_plateau_conditions (r : ℝ) (R : 1 ≤ r) (n m : ℕ) (MN : m ≤ n) :
    ∃ d ≤ n-m,
      ((m:ℝ)*geoPrefix r d ≤ (n+1-d:ℕ)) ∧
      (∀ e ≤ n-m,(m:ℝ)*geoPrefix r e ≤ (n+1-e:ℕ)→e ≤ d) ∧
      0 ≤ plateauFirst r (m+1) (n+1-d) d ∧ plateauFirst r (m+1) (n+1-d) d ≤ plateauGain r (m+1) (n+1-d) d := by
  classical
  let J := (range (n-m+1)).filter (fun d=>(m:ℝ)*geoPrefix r d ≤ (n+1-d:ℕ))
  have JN : J.Nonempty := ⟨0,by simp [J,geoPrefix];positivity⟩
  let d := J.max' JN
  have Hd : d∈J := J.max'_mem JN
  have H1 : d ≤ n-m := by have := mem_range.mp (mem_filter.mp Hd).1;omega
  have H2 : (m:ℝ)*geoPrefix r d ≤ (n+1-d:ℕ) := (mem_filter.mp Hd).2
  have T : m+1 ≤ n+1-d := by omega
  obtain ⟨_,_,F,G,_⟩ := plateau_gain_properties r R (m+1) (n+1-d) d (by omega) T
  refine ⟨d,H1,H2,?_,F.mpr (by simpa using H2),G.mpr ?_⟩
  · intro e he h;exact J.le_max' e (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
  · by_cases h : d=n-m
    · have E : n+1-d=m+1 := by omega
      rw [E]
      simpa using mul_le_mul_of_nonneg_left (geoPrefix_succ_ge_one r (by linarith) d) (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    · have D : d+1 < n-m+1 := by omega
      have X : d+1∉J := fun hx=>by have := J.le_max' _ hx;omega
      have Y : ¬(m:ℝ)*geoPrefix r (d+1)≤(n+1-(d+1):ℕ) := by
        intro HY;exact X (mem_filter.mpr ⟨mem_range.mpr D,HY⟩)
      have ZZ : ((n+1-d:ℕ):ℝ)-1=(n+1-(d+1):ℕ) := by
        rw [show n+1-(d+1)=n+1-d-1 by omega,Nat.cast_sub (by omega : 1 ≤ n+1-d),Nat.cast_one]
      rw [ZZ]
      simpa using (lt_of_not_ge Y).le

theorem shared_asymmetric_exact (a b : ℝ) (A : 0 < a) (B : 0 < b) (n m : ℕ) (MN : m ≤ n) :
    let C := min a b
    let r := max a b/C
    ∃ d ≤ n-m, ((m:ℝ)*geoPrefix r d ≤ (n+1-d:ℕ)) ∧
      (∀ e ≤ n-m,(m:ℝ)*geoPrefix r e ≤ (n+1-e:ℕ)→e ≤ d) ∧
      sharedUpper a b n m (C*(1-plateauGain r (m+1) (n+1-d) d)) ∧
      sharedLower a b n m (C*(1-plateauGain r (m+1) (n+1-d) d)) ∧
      (∀ e ≤ n-m,plateauGain r (m+1) (n+1-d) d ≤ plateauGain r (m+1) (n+1-e) e) := by
  dsimp only
  let C := min a b
  let r := max a b/C
  have CP : 0 < C := lt_min A B
  have R : 1 ≤ r := by
    unfold r;apply (le_div_iff₀ CP).2;rw [one_mul];exact (min_le_left _ _).trans (le_max_left _ _)
  obtain ⟨d,H,T,L,Z0,ZG⟩ := largest_plateau_conditions r R n m MN
  let v := 1-plateauGain r (m+1) (n+1-d) d
  have U := sharedUpper_scale r 1 C v CP.le n m (shared_plateau_upper r R n m d MN H Z0 ZG)
  have D := sharedLower_scale r 1 C v CP.le n m (shared_plateau_lower r R n m d MN H)
  have F : C*r=max a b := by unfold r;field_simp
  rw [F,mul_one] at U D
  refine ⟨d,H,T,L,?_,?_,plateau_gain_minimal r R n m d MN H Z0 ZG⟩
  · by_cases h : b ≤ a
    · simpa [C,max_eq_left h,min_eq_right h,r,v] using U
    · have h' : a ≤ b := le_of_not_ge h
      have U' := sharedUpper_rev _ _ _ _ _ U
      simpa [C,max_eq_right h',min_eq_left h',r,v] using U'
  · by_cases h : b ≤ a
    · simpa [C,max_eq_left h,min_eq_right h,r,v] using D
    · have h' : a ≤ b := le_of_not_ge h
      have D' := sharedLower_rev _ _ _ _ _ D
      simpa [C,max_eq_right h',min_eq_left h',r,v] using D'

theorem shared_advised_general_exact {U : Type} [Fintype U] {n m : ℕ}
    (a b : ℝ) (π : U→ℝ) (PS : ∑ u,π u=1)
    (E : U→Fin (n+1)→Fin (m+1)→ℝ)
    (D : U→Fin (m+1)→Fin (n+1)→ℝ)
    (Q : U→Fin (n+1)→Fin (m+1)→Fin (n+1)→(Fin 2 × Fin 2)→Fin 7→ℝ)
    (ES : ∀ u k,∑ z,E u k z=1) (DS : ∀ u z,∑ j,D u z j=1)
    (QN : ∀ u k z j t v,0 ≤ Q u k z j t v)
    (QS : ∀ u k z j t,∑ v,Q u k z j t v=1)
    (O : ∀ u k z j t v,0 < Q u k z j t v→∀ v',phaseReceiver k j t v'≤phaseReceiver k j t v)
    (k : Fin (n+1)) :
    (∑ u,π u*advisedReward a b (E u) (D u) (Q u) k)=1-(∑ u,π u*privateRisk a b (E u) (D u) k) := by
  simp_rw [advised_reward_exact a b _ _ _ (ES _) (DS _) (QN _) (QS _) (O _),
    mul_sub,mul_one,sum_sub_distrib,PS]

#print axioms plateau_gain_minimal
#print axioms largest_plateau_conditions
#print axioms shared_asymmetric_exact
#print axioms shared_advised_general_exact
end
end DecisionStoppingAdvice
