import MathProofs.DecisionStoppingCompatibilityErasure
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset DecisionStoppingTiming.Horizon
variable {S Ω:Type} [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Ω]
def MultiErasureJoint (r:ℕ→ℝ) (μ:Ω→ℝ) (sig:ℕ→Ω→Option S) (truth:Ω→S):Prop:=
  ∀ k s v,(∑ x,if truth x=s ∧ sig k x=v then μ x else 0)=
    erasureChannel (r k) s v/(Fintype.card S:ℝ)

theorem multi_erasure_support (r:ℕ→ℝ) (m:ℕ) (μ:Ω→ℝ) (P:∀ x,0<μ x)
    (sig:ℕ→Ω→Option S) (truth:Ω→S) (J:MultiErasureJoint r μ sig truth) (R:r m=1):
    (∀ x,sig m x≠none) ∧ (∀ k x t,sig k x=some t→truth x=t):=by
  classical
  have H (k:ℕ) (x:Ω):μ x≤erasureChannel (r k) (truth x) (sig k x)/(Fintype.card S:ℝ):=by
    rw [←J]
    have L:=single_le_sum (f:=fun z=>if truth z=truth x ∧ sig k z=sig k x then μ z else 0)
      (fun z _=>by dsimp;split_ifs <;> simp [(P z).le]) (mem_univ x)
    simpa using L
  constructor
  · intro x E
    have L:=H m x
    rw [E,R] at L
    simp [erasureChannel] at L
    linarith [P x]
  · intro k x t E
    by_contra h
    have L:=H k x
    rw [E] at L
    simp [erasureChannel,h] at L
    linarith [P x]

theorem multi_erasure_reveal (r:ℕ→ℝ) (m:ℕ) (μ:Ω→ℝ) (P:∀ x,0<μ x)
    (sig:ℕ→Ω→Option S) (truth:Ω→S) (J:MultiErasureJoint r μ sig truth) (R:r m=1) (k:ℕ):
    (∑ x,if sig k x≠none then μ x else 0)=r k:=by
  classical
  have C:=(multi_erasure_support r m μ P sig truth J R).2
  have E (x:Ω):(if sig k x≠none then μ x else 0)=
      ∑ s:S,if truth x=s ∧ sig k x=some s then μ x else 0:=by
    cases H:sig k x with
    | none=>simp
    | some t=>rw [C k x t H];simp
  simp_rw [E]
  rw [sum_comm]
  have J' (s:S):(∑ x,if truth x=s ∧ sig k x=some s then μ x else 0)=erasureChannel (r k) s (some s)/(Fintype.card S:ℝ):=J k s (some s)
  simp_rw [J']
  simp only [erasureChannel,if_pos rfl]
  have D:(Fintype.card S:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  simp [sum_const]
  field_simp

theorem multi_erasure_first_reveal (c:ℕ→ℝ) (n m:ℕ) (M:m≤n)
    (C0:c 0=0) (CM:∀ k,c k≤c (k+1)) (HC:2≤Fintype.card S)
    (U:c m≤stateCap S) (Cut:∀ k, m < k → k ≤ n →stateCap S≤c k)
    (μ:Ω→ℝ) (P:∀ x,0<μ x) (Mass:∑ x,μ x=1)
    (sig:ℕ→Ω→Option S) (truth:Ω→S)
    (J:MultiErasureJoint (revealCurve (fun j=>c j/stateCap S) m) μ sig truth):
    ∃ τ:Ω→ℕ,(∀ x,τ x ≤ m) ∧
      (∀ k x y,(∀ i ≤ k,sig i x=sig i y)→(τ x ≤ k ↔ τ y ≤ k)) ∧
      (∀ x,sig (τ x) x=some (truth x)) ∧
      1-(∑ k∈range (m+1),c k*(∑ x,if τ x=k then μ x else 0))-(1-c m)≥
        ∑ k∈range n,max 0 (1-c (k+1)/stateCap S)*(c (k+1)-c k):=by
  classical
  let d (k:ℕ):ℝ:=c k/stateCap S
  let r:=revealCurve d m
  have R:r m=1:=revealCurve_terminal d m
  obtain ⟨terminal,correct⟩:=multi_erasure_support r m μ P sig truth J R
  let flag (k:ℕ) (x:Ω):Fin 3:=if sig k x=none then 2 else 0
  have eqv (k:ℕ) (x:Ω):(flag k x).val≠2 ↔ sig k x≠none:=by
    unfold flag;split_ifs <;> simp_all
  obtain ⟨τ,T,C,E,H⟩:=first_reveal_nonanticipation flag m (fun x=>(eqv m x).2 (terminal x))
  let p (k:ℕ):ℝ:=∑ x,if τ x=k then μ x else 0
  have Total:partialMass p m=1:=first_reveal_total μ τ m T Mass
  have G:∀ k, k < m → 1-d m+d k≤partialMass p k:=by
    intro k K
    have B:=first_reveal_cdf μ (fun x=>(P x).le) τ (fun k x=>sig k x≠none)
      (fun k x Q=>(E k x).2 ⟨k,le_rfl,(eqv k x).2 Q⟩) k
    rw [multi_erasure_reveal r m μ P sig truth J R k] at B
    simpa [r,revealCurve,min_eq_left K.le,p] using B
  refine ⟨τ,T,?_,?_,scaled_erasure_premium c p n m M C0 CM HC U Cut Total G⟩
  · intro k x y h
    apply H k x y
    intro i hi
    simp [flag,h i hi]
  · intro x
    have Q: sig (τ x) x≠none:=(eqv _ _).1 (C x)
    cases V:sig (τ x) x with
    | none=>exact (Q V).elim
    | some t=>rw [correct _ _ _ V]

#print axioms multi_erasure_support
#print axioms multi_erasure_reveal
#print axioms multi_erasure_first_reveal
end
end DecisionStoppingGeneralPayoff
