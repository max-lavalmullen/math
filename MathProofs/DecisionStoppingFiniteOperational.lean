import MathProofs.DecisionStoppingFinitePrefix
namespace DecisionStoppingGeneralPayoff
noncomputable section
open MeasureTheory Finset Set Filter
open scoped MeasureTheory ENNReal
variable {X H S A:Type*} [Fintype X] [Fintype H] [DecidableEq H] [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
variable [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace H] [MeasurableSingletonClass H]

def finitePolicyNet (p:X→ℝ) (state:X→S) (u:S→A→ℝ)
    (W:ℕ→A→X→ℝ) (w:ℕ→X→ℝ) (c:ℕ→ℝ) (n:ℕ):ℝ:=
  ∑ i∈range (n+1),((∑ a,∑ x,p x*(W i a x*u (state x) a))-c i*(∑ x,p x*w i x))

theorem finitePolicyNet_integral (p:X→ℝ) (pn:∀ x,0≤p x) (pt:∑ x,p x=1)
    (state:X→S) (u:S→A→ℝ) (W:ℕ→A→X→ℝ) (w:ℕ→X→ℝ) (c:ℕ→ℝ) (n:ℕ):
    menuNet (μ:=finiteLaw p pn pt) univ (stateReward u (stateBasis state)) W w c n
      =finitePolicyNet p state u W w c n:=by
  unfold menuNet finitePolicyNet
  simp_rw [stateBasis_reward,finiteLaw_integral p pn pt]

def finiteLawValue (p:X→ℝ) (F:Filtration ℕ (inferInstance:MeasurableSpace X))
    (L:ℝ) (M:S→ℝ) (u:S→A→ℝ) (state:X→S) (i:ℕ):ℝ:=by
  classical
  exact if hp:(∀ x,0≤p x) ∧ (∑ x,p x)=1 then
    affinePrefix (μ:=finiteLaw p hp.1 hp.2) F univ
      (fun x=>∑ s,stateBasis state s x*M s-L) L
      (capReward L (fun s a=>M s-u s a) (stateBasis state)) i
    else 0

theorem finiteLawValue_spec (p:X→ℝ) (pn:∀ x,0≤p x) (pt:∑ x,p x=1)
    (F:Filtration ℕ (inferInstance:MeasurableSpace X)) (L:ℝ) (M:S→ℝ) (u:S→A→ℝ)
    (state:X→S) (i:ℕ):
    finiteLawValue p F L M u state i=
      affinePrefix (μ:=finiteLaw p pn pt) F univ
        (fun x=>∑ s,stateBasis state s x*M s-L) L
        (capReward L (fun s a=>M s-u s a) (stateBasis state)) i:=by
  classical
  unfold finiteLawValue
  rw [dif_pos ⟨pn,pt⟩]

/-- For arbitrary coherent finite laws in a convex ambiguity set, every
common feasible adaptive stopping-action policy is matched up to Γ by a
single common independent-date policy. Full-history actions, actual
conditional expectation, and the discrete law vectors agree exactly. -/
theorem finite_adaptive_to_independent_date
    (L:ℝ) (LP:0<L) (M:S→ℝ) (u:S→A→ℝ) (state:X→S)
    (MN:∀ s,0≤M s ∧ M s≤1)
    (Loss:∀ s a,0≤M s-u s a ∧ M s-u s a≤1)
    (Cap:∀ p:S→ℝ,(∀ s,0≤p s)→(∑ s,p s)=1→∃ a,∑ s,p s*(M s-u s a)≤L)
    (F:Filtration ℕ (inferInstance:MeasurableSpace X)) (h:ℕ→X→H)
    (FE:∀ i,F i=MeasurableSpace.comap (h i) inferInstance)
    (W:ℕ→A→X→ℝ) (w:ℕ→X→ℝ)
    (WA:∀ i a,StronglyMeasurable[F i] (W i a))
    (WB:∀ i a x,0≤W i a x ∧ W i a x≤1)
    (EW:∀ i x,w i x=∑ a,W i a x)
    (wA:∀ i,StronglyMeasurable[F i] (w i))
    (wB:∀ i x,0≤w i x ∧ w i x≤1)
    (wS:∀ i x,∑ j∈range (i+1),w j x≤1)
    (c:ℕ→ℝ) (C0:c 0=0) (CN:∀ i,0≤c i) (CM:∀ i,c i≤c (i+1))
    (n:ℕ) (Total:∀ x,∑ i∈range (n+1),w i x=1)
    (K:Set (X→ℝ)) (hK:Convex ℝ K) (ne:K.Nonempty)
    (valid:∀ p∈K,(∀ x,0≤p x) ∧ (∑ x,p x)=1)
    (R:ℝ) (lower:∀ p∈K,R≤finitePolicyNet p state u W w c n):
    let α:Fin (n+1)→ℝ:=fun i=>compatibilityWeight c L n i.val
    let Γ:=∑ i∈range n,max 0 (1-c (i+1)/L)*(c (i+1)-c i)
    (∀ i,0≤α i) ∧ (∑ i,α i)=1 ∧
    ∃ lottery:(Fin (n+1)→H→A)→ℝ,(∀ q,0≤lottery q) ∧ (∑ q,lottery q)=1 ∧
      ∀ p∈K,R-Γ≤∑ q,lottery q*(∑ i,α i*((∑ x,p x*u (state x) (q i (h i.val x)))-c i.val)):=by
  classical
  let v (p:X→ℝ) (i:ℕ):ℝ:=finiteLawValue p F L M u state i
  let reward (i:Fin (n+1)) (q:H→A) (x:X):ℝ:=u (state x) (q (h i.val x))
  have att:∀ p∈K,∀ i:Fin (n+1),∃ q:H→A,∑ x,p x*reward i q x=v p i.val:=by
    intro p hp i
    obtain ⟨pn,pt⟩:=valid p hp
    obtain ⟨_,q,hq⟩:=finite_cap_prefix (finiteLaw p pn pt) L LP M u state MN Loss Cap F i.val (h i.val) (FE i.val)
    refine ⟨q,?_⟩
    rw [←finiteLaw_integral p pn pt (reward i q),show v p i.val= _ from finiteLawValue_spec p pn pt F L M u state i.val]
    exact hq
  have upper:∀ p∈K,R≤∑ i∈range (n+1),compatibilityWeight c L n i*v p i:=by
    intro p hp
    obtain ⟨pn,pt⟩:=valid p hp
    let μ:=finiteLaw p pn pt
    have N:∀ s,∀ᵐ x ∂μ,0≤stateBasis state s x:=fun s=>Eventually.of_forall (fun x=>by unfold stateBasis;split <;> norm_num)
    have T:∀ᵐ x ∂μ,∑ s,stateBasis state s x=1:=Eventually.of_forall (by intro x;simp [stateBasis])
    have Q:=cap_state_net_weighted_upper (μ:=μ) L LP F M u (stateBasis state)
      (fun _=>Integrable.of_finite) N T MN Loss W (fun _ _=>Integrable.of_finite)
      WA (fun i a=>Eventually.of_forall (WB i a)) w
      (fun i=>Eventually.of_forall (EW i)) (fun _=>Integrable.of_finite) wA
      (fun i=>Eventually.of_forall (wB i)) (fun i=>Eventually.of_forall (wS i))
      c C0 CN CM n (Eventually.of_forall Total)
    rw [show menuNet (μ:=μ) univ (stateReward u (stateBasis state)) W w c n=
      finitePolicyNet p state u W w c n from finitePolicyNet_integral p pn pt state u W w c n] at Q
    apply (lower p hp).trans (Q.trans_eq ?_)
    apply sum_congr rfl
    intro i _
    rw [show v p i=_ from finiteLawValue_spec p pn pt F L M u state i]
  exact cost_lottery_transfer n c L LP C0 CM reward K hK ne v R att upper

#print axioms finitePolicyNet_integral
#print axioms finiteLawValue_spec
#print axioms finite_adaptive_to_independent_date
end
end DecisionStoppingGeneralPayoff
