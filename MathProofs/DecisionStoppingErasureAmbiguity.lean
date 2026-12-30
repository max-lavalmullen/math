import MathProofs.DecisionStoppingCommonReveal
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset Set DecisionStoppingTiming.Horizon
variable {S:Type} [Fintype S] [Nonempty S] [DecidableEq S]
abbrev ErasurePath (S:Type) (n:ℕ):=S×(Fin (n+1)→Option S)
def erasureAmbiguity (prior:S→ℝ) (r:ℕ→ℝ) (n:ℕ):Set (ErasurePath S n→ℝ):=
  {p | (∀ x,0≤p x) ∧ (∑ x,p x)=1 ∧ PriorErasureJoint prior r p (pathSignal n) Prod.fst}
theorem erasureAmbiguity_convex (prior:S→ℝ) (r:ℕ→ℝ) (n:ℕ):
    Convex ℝ (erasureAmbiguity prior r n):=by
  intro p hp q hq a b ha hb hab
  obtain ⟨pn,pt,pj⟩:=hp
  obtain ⟨qn,qt,qj⟩:=hq
  refine ⟨fun x=>add_nonneg (mul_nonneg ha (pn x)) (mul_nonneg hb (qn x)),?_,?_⟩
  · change (∑ x,(a*p x+b*q x))=1
    rw [sum_add_distrib,←mul_sum,←mul_sum,pt,qt,mul_one,mul_one,hab]
  · intro k s v
    change (∑ x,if x.1=s ∧ pathSignal n k x=v then a*p x+b*q x else 0)=_
    have E (x:ErasurePath S n):
        (if x.1=s ∧ pathSignal n k x=v then a*p x+b*q x else 0)=
        a*(if x.1=s ∧ pathSignal n k x=v then p x else 0)+
        b*(if x.1=s ∧ pathSignal n k x=v then q x else 0):=by split <;> simp_all
    simp_rw [E,sum_add_distrib,←mul_sum,pj k s v,qj k s v,←add_mul,hab,one_mul]

theorem erasureAmbiguity_nonempty (prior:S→ℝ) (PN:∀ s,0≤prior s) (PT:∑ s,prior s=1)
    (L:ℝ) (LP:0<L) (c:ℕ→ℝ) (n m:ℕ) (mn:m≤n) (C0:c 0=0) (CM:Monotone c) (U:c m≤L):
    (erasureAmbiguity prior (revealCurve (fun k=>c k/L) m) n).Nonempty:=by
  exact ⟨_,canonical_nested_joint prior PN PT L LP c n m mn C0 CM U⟩

variable {A:Type} [Fintype A] [Nonempty A] [DecidableEq A]
def prefixHistory (n k:ℕ) (x:ErasurePath S n):Fin (n+1)→Option S:=
  fun j=>if j.val≤k then pathSignal n j.val x else none
theorem prefixHistory_eq (n k:ℕ) (x y:ErasurePath S n):
    prefixHistory n k x=prefixHistory n k y ↔ ∀ i≤k,pathSignal n i x=pathSignal n i y:=by
  constructor
  · intro H i hi
    have h:min i n≤k:=(min_le_left _ _).trans hi
    have E:=congrFun H ⟨min i n,by omega⟩
    simpa [prefixHistory,h,pathSignal,min_assoc] using E
  · intro H
    funext j
    by_cases h:j.val≤k
    · simp [prefixHistory,h,H j.val h]
    · simp [prefixHistory,h]
theorem prefixHistory_nested (n k l:ℕ) (kl:k≤l) (x y:ErasurePath S n)
    (E:prefixHistory n l x=prefixHistory n l y):prefixHistory n k x=prefixHistory n k y:=
  (prefixHistory_eq n k x y).2 (fun i hi=>(prefixHistory_eq n l x y).1 E i (hi.trans kl))
theorem reveal_action_adapted (n m k:ℕ) (x y:ErasurePath S n)
    (E:prefixHistory n k x=prefixHistory n k y) (oracle:S→A) (a0 a:A):
    (if deadlineReveal (pathSignal n) m x=k ∧ (pathSignal n k x).elim a0 oracle=a then (1:ℝ) else 0)=
    (if deadlineReveal (pathSignal n) m y=k ∧ (pathSignal n k y).elim a0 oracle=a then 1 else 0):=by
  have H:∀ i≤k,pathSignal n i x=pathSignal n i y:=(prefixHistory_eq n k x y).1 E
  simp only [H k le_rfl,deadlineReveal_eq_adapted _ _ _ _ _ H]
#print axioms erasureAmbiguity_convex
#print axioms erasureAmbiguity_nonempty
#print axioms prefixHistory_eq
#print axioms prefixHistory_nested
#print axioms reveal_action_adapted
end
end DecisionStoppingGeneralPayoff
