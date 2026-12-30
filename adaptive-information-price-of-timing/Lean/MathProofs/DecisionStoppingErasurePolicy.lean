import MathProofs.DecisionStoppingErasureSharpWitness
namespace DecisionStoppingGeneralPayoff
noncomputable section
open MeasureTheory Finset Set DecisionStoppingTiming.Horizon
variable {X H B:Type*} [Finite H] [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace B]
theorem measurable_of_fibers (h:X→H) (f:X→B)
    (E:∀ x y,h x=h y→f x=f y):Measurable[MeasurableSpace.comap h inferInstance] f:=by
  intro s hs
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨h '' (f ⁻¹' s),(Set.toFinite _).measurableSet,?_⟩
  ext x
  constructor
  · rintro ⟨y,hy,hyx⟩
    change f x∈s
    rw [←E y x hyx]
    exact hy
  · intro hx
    exact ⟨x,hx,rfl⟩

variable {S A:Type} [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A] [DecidableEq A]
def pathFiltration (n:ℕ) [MeasurableSpace (ErasurePath S n)] [MeasurableSingletonClass (ErasurePath S n)]
    [MeasurableSpace (Fin (n+1)→Option S)] [MeasurableSingletonClass (Fin (n+1)→Option S)]:
    Filtration ℕ (inferInstance:MeasurableSpace (ErasurePath S n)) where
  seq i:=MeasurableSpace.comap (prefixHistory n i) inferInstance
  mono' i j ij:=(measurable_of_fibers (prefixHistory n j) (prefixHistory n i) (fun x y=>prefixHistory_nested n i j ij x y)).comap_le
  le' i:=(measurable_of_finite (prefixHistory n i)).comap_le

def revealW (n m:ℕ) (oracle:S→A) (a0:A) (k:ℕ) (a:A) (x:ErasurePath S n):ℝ:=
  if deadlineReveal (pathSignal n) m x=k ∧ (pathSignal n k x).elim a0 oracle=a then 1 else 0
def revealw (n m:ℕ) (k:ℕ) (x:ErasurePath S n):ℝ:=
  if deadlineReveal (pathSignal n) m x=k then 1 else 0
theorem revealW_sum (n m k:ℕ) (oracle:S→A) (a0:A) (x:ErasurePath S n):
    ∑ a,revealW n m oracle a0 k a x=revealw n m k x:=by
  by_cases h:deadlineReveal (pathSignal n) m x=k <;> simp [revealW,revealw,h]
theorem revealw_partial (n m i:ℕ) (x:ErasurePath S n):
    (∑ k∈range (i+1),revealw n m k x)≤1:=by
  unfold revealw
  rw [sum_ite_eq (range (i+1)) (deadlineReveal (pathSignal n) m x)]
  split <;> norm_num
theorem revealw_full (n m:ℕ) (mn:m≤n) (x:ErasurePath S n):
    (∑ k∈range (n+1),revealw n m k x)=1:=by
  unfold revealw
  rw [sum_ite_eq (range (n+1)) (deadlineReveal (pathSignal n) m x),if_pos (mem_range.mpr (Nat.lt_succ_of_le ((deadlineReveal_bound _ _ _).trans mn)))]
theorem revealW_measurable (n m:ℕ)
    [MeasurableSpace (ErasurePath S n)] [MeasurableSingletonClass (ErasurePath S n)]
    [MeasurableSpace (Fin (n+1)→Option S)] [MeasurableSingletonClass (Fin (n+1)→Option S)]
    (oracle:S→A) (a0:A) (k:ℕ) (a:A):
    StronglyMeasurable[(pathFiltration (S:=S) n) k] (revealW n m oracle a0 k a):=by
  exact (measurable_of_fibers (prefixHistory n k) _ (fun x y H=>reveal_action_adapted n m k x y H oracle a0 a)).stronglyMeasurable
theorem revealw_measurable (n m:ℕ)
    [MeasurableSpace (ErasurePath S n)] [MeasurableSingletonClass (ErasurePath S n)]
    [MeasurableSpace (Fin (n+1)→Option S)] [MeasurableSingletonClass (Fin (n+1)→Option S)]
    (k:ℕ):
    StronglyMeasurable[(pathFiltration (S:=S) n) k] (revealw n m k):=by
  apply Measurable.stronglyMeasurable
  apply measurable_of_fibers (prefixHistory n k)
  intro x y H
  simp only [revealw,deadlineReveal_eq_adapted (pathSignal n) m k x y ((prefixHistory_eq n k x y).1 H)]

theorem reveal_policy_net (n m:ℕ) (mn:m≤n) (p:ErasurePath S n→ℝ) (u:S→A→ℝ)
    (c:ℕ→ℝ) (oracle:S→A) (a0:A):
    finitePolicyNet p Prod.fst u (revealW n m oracle a0) (revealw n m) c n=
      ∑ x,p x*(u x.1 ((pathSignal n (deadlineReveal (pathSignal n) m x) x).elim a0 oracle)-c (deadlineReveal (pathSignal n) m x)):=by
  classical
  unfold finitePolicyNet
  have E (i:ℕ):(∑ a,∑ x,p x*(revealW n m oracle a0 i a x*u x.1 a))=
    ∑ x,if deadlineReveal (pathSignal n) m x=i then p x*u x.1 ((pathSignal n i x).elim a0 oracle) else 0:=by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    by_cases h:deadlineReveal (pathSignal n) m x=i <;> simp [revealW,h,ite_mul,mul_ite]
  simp_rw [E,revealw,mul_sum,mul_ite,mul_zero,←sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  let τ:=deadlineReveal (pathSignal n) m x
  have Q:(∑ i∈range (n+1), ((if τ=i then p x*u x.1 ((pathSignal n i x).elim a0 oracle) else 0) -
      (if τ=i then c i*p x else 0)))=
        ∑ i∈range (n+1), if τ=i then p x*(u x.1 ((pathSignal n i x).elim a0 oracle)-c i) else 0:=by
    apply sum_congr rfl
    intro i _
    split_ifs <;> ring
  simp only [mul_one]
  rw [Q,sum_ite_eq (range (n+1)) τ,if_pos (mem_range.mpr (Nat.lt_succ_of_le ((deadlineReveal_bound _ _ _).trans mn)))]

#print axioms measurable_of_fibers
#print axioms revealW_sum
#print axioms revealw_partial
#print axioms revealw_full
#print axioms revealW_measurable
#print axioms revealw_measurable
#print axioms reveal_policy_net
end
end DecisionStoppingGeneralPayoff
