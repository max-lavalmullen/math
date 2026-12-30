import MathProofs.DecisionStoppingFiniteOperational
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset DecisionStoppingTiming.Horizon
variable {X Y:Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
def finitePush (p:X→ℝ) (f:X→Y) (y:Y):ℝ:=∑ x,if f x=y then p x else 0
theorem finitePush_nonneg (p:X→ℝ) (h:∀ x,0≤p x) (f:X→Y) (y:Y):0≤finitePush p f y:=by
  unfold finitePush
  apply sum_nonneg
  intro x _
  split <;> simp [h]
theorem finitePush_expectation (p:X→ℝ) (f:X→Y) (g:Y→ℝ):
    ∑ y,finitePush p f y*g y=∑ x,p x*g (f x):=by
  unfold finitePush
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [ite_mul,zero_mul]
  simp
theorem finitePush_total (p:X→ℝ) (f:X→Y):∑ y,finitePush p f y=∑ x,p x:=by
  simpa using finitePush_expectation p f (fun _=>1)
variable {S:Type} [Fintype S] [Nonempty S] [DecidableEq S]
def pathSignal (n:ℕ) (k:ℕ) (x:S×(Fin (n+1)→Option S)):Option S:=
  x.2 ⟨min k n,by omega⟩
def nestedPath (n m:ℕ) (x:S×Fin (m+1)):S×(Fin (n+1)→Option S):=
  (x.1,fun j=>multiNestedSignal m j.val x)
theorem nestedPath_signal (n m:ℕ) (mn:m≤n) (x:S×Fin (m+1)) (k:ℕ):
    pathSignal n k (nestedPath n m x)=multiNestedSignal m k x:=by
  unfold pathSignal nestedPath multiNestedSignal
  have E : x.2.val ≤ min k n ↔ x.2.val ≤ k := by
    rw [le_min_iff]
    exact ⟨And.left,fun h=>⟨h,by omega⟩⟩
  simp [E]
theorem canonical_nested_joint (prior:S→ℝ) (PN:∀ s,0≤prior s) (PT:∑ s,prior s=1)
    (L:ℝ) (LP:0<L) (c:ℕ→ℝ) (n m:ℕ) (mn:m≤n) (C0:c 0=0) (CM:Monotone c) (U:c m≤L):
    let r:=revealCurve (fun j=>c j/L) m
    let p:=finitePush (priorNestedMass prior r m) (nestedPath n m)
    (∀ x,0≤p x) ∧ (∑ x,p x)=1 ∧ PriorErasureJoint prior r p (pathSignal n) Prod.fst:=by
  dsimp
  obtain ⟨N,T,J⟩:=cap_nested_valid prior PN PT L LP c m C0 CM U
  refine ⟨finitePush_nonneg _ N _,(finitePush_total _ _).trans T,?_⟩
  intro k s v
  let r:=revealCurve (fun j=>c j/L) m
  let f:=nestedPath (S:=S) n m
  have E:=finitePush_expectation (priorNestedMass prior r m) f
    (fun y=>if y.1=s ∧ pathSignal n k y=v then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at E
  rw [E]
  simp only [f,nestedPath_signal n m mn]
  exact J k s v
theorem canonical_nested_date_upper {A:Type} [Fintype A]
    (prior:S→ℝ) (PN:∀ s,0≤prior s)
    (L:ℝ) (LP:0<L) (c:ℕ→ℝ) (n m k:ℕ) (mn:m≤n)
    (C0:c 0=0) (CM:Monotone c) (U:c m≤L)
    (u:S→A→ℝ) (M:S→ℝ) (UM:∀ s a,u s a≤M s)
    (BL:∀ a,∑ s,prior s*u s a≤(∑ s,prior s*M s)-L)
    (prob:(S×(Fin (n+1)→Option S))→A→ℝ)
    (WN:∀ x a,0≤prob x a) (WT:∀ x,∑ a,prob x a=1)
    (NA:∀ x y,(∀ i≤k,pathSignal n i x=pathSignal n i y)→prob x=prob y):
    let p:=finitePush (priorNestedMass prior (revealCurve (fun j=>c j/L) m) m) (nestedPath n m)
    (∑ x,p x*(∑ a,prob x a*u x.1 a))-c k≤(∑ s,prior s*M s)-c m:=by
  dsimp
  rw [finitePush_expectation]
  apply cap_nested_date_upper prior PN L LP c m k C0 CM U u M UM BL
    (fun x=>prob (nestedPath n m x)) (fun x a=>WN _ a) (fun x=>WT _) 
  intro x y H
  apply NA
  intro i hi
  rw [nestedPath_signal n m mn,nestedPath_signal n m mn]
  exact H i hi

#print axioms finitePush_nonneg
#print axioms finitePush_expectation
#print axioms finitePush_total
#print axioms nestedPath_signal
#print axioms canonical_nested_joint
#print axioms canonical_nested_date_upper
end
end DecisionStoppingGeneralPayoff
