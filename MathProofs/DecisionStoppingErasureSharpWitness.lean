import MathProofs.DecisionStoppingErasureAmbiguity
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset Set DecisionStoppingTiming.Horizon
variable {S A:Type} [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A] [DecidableEq A]

def pathDatePayoff (n k:ℕ) (p:ErasurePath S n→ℝ) (u:S→A→ℝ) (c:ℕ→ℝ)
    (q:(Fin (n+1)→Option S)→A):ℝ:=
  (∑ x,p x*u x.1 (q (prefixHistory n k x)))-c k

theorem nested_pure_date_upper (prior:S→ℝ) (PN:∀ s,0≤prior s)
    (L:ℝ) (LP:0<L) (c:ℕ→ℝ) (n m k:ℕ) (mn:m≤n)
    (C0:c 0=0) (CM:Monotone c) (U:c m≤L)
    (u:S→A→ℝ) (M:S→ℝ) (UM:∀ s a,u s a≤M s)
    (BL:∀ a,∑ s,prior s*u s a≤(∑ s,prior s*M s)-L)
    (q:(Fin (n+1)→Option S)→A):
    let p:=finitePush (priorNestedMass prior (revealCurve (fun j=>c j/L) m) m) (nestedPath n m)
    pathDatePayoff n k p u c q≤(∑ s,prior s*M s)-c m:=by
  let prob (x:ErasurePath S n) (a:A):ℝ:=if q (prefixHistory n k x)=a then 1 else 0
  have T:=canonical_nested_date_upper prior PN L LP c n m k mn C0 CM U u M UM BL prob
    (fun x a=>by unfold prob;split <;> norm_num)
    (fun x=>by simp [prob])
    (fun x y H=>by unfold prob; rw [show prefixHistory n k x=prefixHistory n k y from (prefixHistory_eq n k x y).2 H])
  simpa [pathDatePayoff,prob] using T

theorem erasure_date_zero (prior:S→ℝ) (L:ℝ) (LP:0<L) (c:ℕ→ℝ) (n m:ℕ)
    (C0:c 0=0) (CM:Monotone c) (u:S→A→ℝ) (M:S→ℝ) (oracle:S→A) (a0:A)
    (OR:∀ s,u s (oracle s)=M s) (BL:(∑ s,prior s*u s a0)=(∑ s,prior s*M s)-L)
    (p:ErasurePath S n→ℝ) (hp:p∈erasureAmbiguity prior (revealCurve (fun j=>c j/L) m) n):
    pathDatePayoff n 0 p u c (fun h=>(h ⟨0,by omega⟩).elim a0 oracle)=(∑ s,prior s*M s)-c m:=by
  have H:=cap_fixed_date_zero prior L LP c m C0 CM p (pathSignal n) Prod.fst hp.2.2 u M oracle a0 OR BL
  simpa [pathDatePayoff,prefixHistory] using H

/-- One common convex ambiguity set, one adverse joint law bounding every
precommitted date lottery, and one common adaptive policy attaining the
sharp premium. No existential policy chosen after nature. -/
theorem sharp_erasure_witness (prior:S→ℝ) (PN:∀ s,0≤prior s) (PT:∑ s,prior s=1)
    (L:ℝ) (LP:0<L) (c:ℕ→ℝ) (n m:ℕ) (mn:m≤n)
    (C0:c 0=0) (CM:∀ k,c k≤c (k+1)) (U:c m≤L) (Cut:∀ k,m<k→k≤n→L≤c k)
    (u:S→A→ℝ) (M:S→ℝ) (oracle:S→A) (a0:A)
    (UM:∀ s a,u s a≤M s) (OR:∀ s,u s (oracle s)=M s)
    (BL:∀ a,∑ s,prior s*u s a≤(∑ s,prior s*M s)-L)
    (E0:(∑ s,prior s*u s a0)=(∑ s,prior s*M s)-L):
    let K:=erasureAmbiguity prior (revealCurve (fun j=>c j/L) m) n
    let B:=(∑ s,prior s*M s)-c m
    let Γ:=∑ k∈range n,max 0 (1-c (k+1)/L)*(c (k+1)-c k)
    let τ:=deadlineReveal (pathSignal n) m
    Convex ℝ K ∧ K.Nonempty ∧
      (∀ p∈K,pathDatePayoff n 0 p u c (fun h=>(h ⟨0,by omega⟩).elim a0 oracle)=B) ∧
      (∃ p∈K,∀ (α:Fin (n+1)→ℝ)
        (w:(Fin (n+1)→(Fin (n+1)→Option S)→A)→ℝ),
        (∀ i,0≤α i)→(∑ i,α i)=1→(∀ q,0≤w q)→(∑ q,w q)=1→
        (∑ q,w q*(∑ i,α i*pathDatePayoff n i.val p u c (q i)))≤B) ∧
      (∀ x,τ x≤n) ∧
      (∀ k x y,prefixHistory n k x=prefixHistory n k y→(τ x≤k↔τ y≤k)) ∧
      (∀ p∈K,(∑ x,p x*(u x.1 ((pathSignal n (τ x) x).elim a0 oracle)-c (τ x)))≥B+Γ):=by
  dsimp
  let cm:=monotone_nat_of_le_succ CM
  let r:=revealCurve (fun j=>c j/L) m
  let p:=finitePush (priorNestedMass prior r m) (nestedPath n m)
  let K:=erasureAmbiguity prior r n
  have hp:p∈K:=canonical_nested_joint prior PN PT L LP c n m mn C0 cm U
  refine ⟨erasureAmbiguity_convex prior r n,⟨p,hp⟩,?_,⟨p,hp,?_⟩,?_,?_,?_⟩
  · intro q hq
    exact erasure_date_zero prior L LP c n m C0 cm u M oracle a0 OR E0 q hq
  · intro α w an aT wn wt
    apply independent_date_upper α w (fun i q=>pathDatePayoff n i.val p u c (q i)) _ an aT wn wt
    intro i q
    exact nested_pure_date_upper prior PN L LP c n m i.val mn C0 cm U u M UM BL (q i)
  · intro x
    exact (deadlineReveal_bound (pathSignal n) m x).trans mn
  · intro k x y E
    exact deadlineReveal_adapted (pathSignal n) m k x y ((prefixHistory_eq n k x y).1 E)
  · intro q hq
    exact common_reveal_guarantee prior PT L LP c n m mn C0 CM U Cut q hq.1 hq.2.1 (pathSignal n) Prod.fst hq.2.2 u M oracle a0 OR

#print axioms nested_pure_date_upper
#print axioms erasure_date_zero
#print axioms sharp_erasure_witness
end
end DecisionStoppingGeneralPayoff
