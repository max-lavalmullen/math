import MathProofs.DecisionStoppingErasurePolicy
namespace DecisionStoppingGeneralPayoff
noncomputable section
open MeasureTheory Finset Set DecisionStoppingTiming.Horizon
variable {S A:Type} [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A] [DecidableEq A]

theorem exact_erasure_adaptive_upper (prior:S→ℝ) (PN:∀ s,0≤prior s) (PT:∑ s,prior s=1)
    (L:ℝ) (LP:0<L) (c:ℕ→ℝ) (n m:ℕ) (mn:m≤n) (C0:c 0=0)
    (CN:∀ i,0≤c i) (CM:∀ k,c k≤c (k+1)) (U:c m≤L) (Cut:∀ k,m<k→k≤n→L≤c k)
    (u:S→A→ℝ) (M:S→ℝ) (oracle:S→A) (a0:A)
    (MN:∀ s,0≤M s ∧ M s≤1)
    (Loss:∀ s a,0≤M s-u s a ∧ M s-u s a≤1)
    (Cap:∀ p:S→ℝ,(∀ s,0≤p s)→(∑ s,p s)=1→∃ a,∑ s,p s*(M s-u s a)≤L)
    (OR:∀ s,u s (oracle s)=M s)
    (BL:∀ a,∑ s,prior s*u s a≤(∑ s,prior s*M s)-L)
    (E0:(∑ s,prior s*u s a0)=(∑ s,prior s*M s)-L)
    [MeasurableSpace (ErasurePath S n)] [MeasurableSingletonClass (ErasurePath S n)]
    [MeasurableSpace (Fin (n+1)→Option S)] [MeasurableSingletonClass (Fin (n+1)→Option S)]
    (W:ℕ→A→ErasurePath S n→ℝ) (w:ℕ→ErasurePath S n→ℝ)
    (WA:∀ i a,StronglyMeasurable[(pathFiltration (S:=S) n) i] (W i a))
    (WB:∀ i a x,0≤W i a x ∧ W i a x≤1)
    (EW:∀ i x,w i x=∑ a,W i a x)
    (wA:∀ i,StronglyMeasurable[(pathFiltration (S:=S) n) i] (w i))
    (wB:∀ i x,0≤w i x ∧ w i x≤1)
    (wS:∀ i x,∑ j∈range (i+1),w j x≤1)
    (Total:∀ x,∑ i∈range (n+1),w i x=1)
    (R:ℝ) (lower:∀ p∈erasureAmbiguity prior (revealCurve (fun j=>c j/L) m) n,
      R≤finitePolicyNet p Prod.fst u W w c n):
    R≤(∑ s,prior s*M s)-c m+∑ k∈range n,max 0 (1-c (k+1)/L)*(c (k+1)-c k):=by
  obtain ⟨kc,kn,_,⟨p,hp,upper⟩,_,_,_⟩:=sharp_erasure_witness prior PN PT L LP c n m mn C0 CM U Cut u M oracle a0
    (fun s a=>sub_nonneg.mp (Loss s a).1) OR BL E0
  obtain ⟨an,aT,lottery,ln,lT,H⟩:=finite_adaptive_to_independent_date L LP M u Prod.fst MN Loss Cap
    (pathFiltration n) (prefixHistory n) (fun _=>rfl) W w WA WB EW wA wB wS c C0 CN CM n Total
    (erasureAmbiguity prior (revealCurve (fun j=>c j/L) m) n) kc kn (fun p hp=>⟨hp.1,hp.2.1⟩) R lower
  have E:=upper (fun i=>compatibilityWeight c L n i.val) lottery an aT ln lT
  have Q:=H p hp
  change _≤(∑ q,lottery q*(∑ i,compatibilityWeight c L n i.val*pathDatePayoff n i.val p u c (q i))) at Q
  linarith

theorem exact_erasure_adaptive_lower (prior:S→ℝ) (PT:∑ s,prior s=1)
    (L:ℝ) (LP:0<L) (c:ℕ→ℝ) (n m:ℕ) (mn:m≤n) (C0:c 0=0)
    (CM:∀ k,c k≤c (k+1)) (U:c m≤L) (Cut:∀ k,m<k→k≤n→L≤c k)
    (u:S→A→ℝ) (M:S→ℝ) (oracle:S→A) (a0:A) (OR:∀ s,u s (oracle s)=M s):
    ∀ p∈erasureAmbiguity prior (revealCurve (fun j=>c j/L) m) n,
    (∑ s,prior s*M s)-c m+∑ k∈range n,max 0 (1-c (k+1)/L)*(c (k+1)-c k)
      ≤finitePolicyNet p Prod.fst u (revealW n m oracle a0) (revealw n m) c n:=by
  intro p hp
  rw [reveal_policy_net n m mn]
  exact common_reveal_guarantee prior PT L LP c n m mn C0 CM U Cut p hp.1 hp.2.1 (pathSignal n) Prod.fst hp.2.2 u M oracle a0 OR
#print axioms exact_erasure_adaptive_upper
#print axioms exact_erasure_adaptive_lower
end
end DecisionStoppingGeneralPayoff
