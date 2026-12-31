import MathProofs.DecisionStoppingTimingHorizonWitness
namespace DecisionStoppingTiming.Horizon
open Finset DecisionStoppingTiming.General
noncomputable section
variable {Ω:Type*} [Fintype Ω]

def GridJoint (n:ℕ) (μ:Ω→ℝ) (signal:ℕ→Ω→Fin 3) (truth:Ω→Fin 2):Prop :=
  ∀ k s v, (∑ x,if truth x=s ∧ signal k x=v then μ x else 0)=gridMarginal n k s v

theorem mass_at_atom_le_cell (μ:Ω→ℝ) (P:∀ x,0≤μ x)
    (signal:ℕ→Ω→Fin 3) (truth:Ω→Fin 2) (k:ℕ) (x:Ω):
    μ x≤∑ z,if truth z=truth x ∧ signal k z=signal k x then μ z else 0:=by
  have Q:=single_le_sum (f:=fun z=>if truth z=truth x ∧ signal k z=signal k x then μ z else 0)
    (fun z _=>by dsimp;split_ifs <;> simp [P z]) (mem_univ x)
  simpa using Q

/-- Zero marginal cells cannot carry any positive-mass trajectory. -/
theorem grid_joint_support (n:ℕ) (μ:Ω→ℝ) (P:∀ x,0<μ x)
    (signal:ℕ→Ω→Fin 3) (truth:Ω→Fin 2) (J:GridJoint n μ signal truth):
    (∀ x,(signal n x).val≠2) ∧
    (∀ k x,(signal k x).val≠2→(signal k x).val=(truth x).val):=by
  constructor
  · intro x H
    have V:signal n x=2:=Fin.ext H
    have C:=mass_at_atom_le_cell μ (fun z=>(P z).le) signal truth n x
    rw [J,V] at C
    have E:gridReveal n n=1:=by unfold gridReveal;rw [min_self];exact div_self (by positivity)
    simp [gridMarginal,E] at C
    linarith [P x]
  · intro k x H
    by_contra E
    have C:=mass_at_atom_le_cell μ (fun z=>(P z).le) signal truth k x
    rw [J] at C
    have A:signal k x≠2:=fun q=>H (congrArg Fin.val q)
    have B:¬((signal k x=0 ∧ truth x=0) ∨ (signal k x=1 ∧ truth x=1)):=by
      rintro (⟨R,S⟩|⟨R,S⟩) <;> apply E <;> rw [R,S] <;> rfl
    simp [gridMarginal,A,B] at C
    linarith [P x]

theorem grid_joint_reveal (n:ℕ) (μ:Ω→ℝ) (P:∀ x,0<μ x)
    (signal:ℕ→Ω→Fin 3) (truth:Ω→Fin 2) (J:GridJoint n μ signal truth)
    (k:ℕ) (K:k<n):
    (∑ x,if (signal k x).val≠2 then μ x else 0)=((k:ℝ)+1)/(n+1):=by
  have R:=(grid_joint_support n μ P signal truth J).2
  have E (x:Ω):(if (signal k x).val≠2 then μ x else 0)=
      (if truth x=0 ∧ signal k x=0 then μ x else 0)+(if truth x=1 ∧ signal k x=1 then μ x else 0):=by
    have A:=R k x
    revert A
    generalize signal k x=z
    generalize truth x=s
    fin_cases z <;> fin_cases s <;> simp
  simp_rw [E]
  rw [sum_add_distrib,J,J]
  simp [gridMarginal,gridReveal,min_eq_left K.le]
/-- First reveal is a valid nonanticipating stopping rule: the event of
stopping by k is completely determined by signal observations through k. -/
theorem first_reveal_nonanticipation (signal:ℕ→Ω→Fin 3) (n:ℕ)
    (terminal:∀ x,(signal n x).val≠2):
    ∃ τ:Ω→ℕ,(∀ x,τ x≤n) ∧ (∀ x,(signal (τ x) x).val≠2) ∧
      (∀ k x,τ x≤k ↔ ∃ i≤k,(signal i x).val≠2) ∧
      (∀ k x y,(∀ i≤k,signal i x=signal i y)→(τ x≤k↔τ y≤k)):=by
  let τ:Ω→ℕ:=fun x=>Nat.find (show ∃ k,(signal k x).val≠2 from ⟨n,terminal x⟩)
  have R (k:ℕ) (x:Ω) (H:(signal k x).val≠2):τ x≤k:=Nat.find_min' _ H
  have T:∀ x,τ x≤n:=fun x=>R n x (terminal x)
  have C:∀ x,(signal (τ x) x).val≠2:=fun x=>Nat.find_spec (show ∃ k,(signal k x).val≠2 from ⟨n,terminal x⟩)
  have E:∀ k x,τ x≤k ↔ ∃ i≤k,(signal i x).val≠2:=by
    intro k x
    constructor
    · intro H;exact ⟨τ x,H,C x⟩
    · rintro ⟨i,H,Q⟩; exact (R i x Q).trans H
  refine ⟨τ,T,C,E,?_⟩
  intro k x y H
  rw [E,E]
  constructor <;> rintro ⟨i,I,Q⟩
  · exact ⟨i,I,by rw [←H i I];exact Q⟩
  · exact ⟨i,I,by rw [H i I];exact Q⟩

theorem grid_joint_sharp (n:ℕ) (μ:Ω→ℝ) (P:∀ x,0<μ x) (M:∑ x,μ x=1)
    (signal:ℕ→Ω→Fin 3) (truth:Ω→Fin 2) (J:GridJoint n μ signal truth):
    ∃ τ:Ω→ℕ,(∀ x,τ x≤n) ∧
      (∀ k x y,(∀ i≤k,signal i x=signal i y)→(τ x≤k↔τ y≤k)) ∧
      (∀ x,(signal (τ x) x).val=(truth x).val) ∧
      1-(∑ k ∈ range (n+1),gridDelay n k*(∑ x,if τ x=k then μ x else 0))-
        (1/2+1/(2*((n:ℝ)+1)))≥(n:ℝ)/(4*((n:ℝ)+1)):=by
  obtain ⟨terminal,correct⟩:=grid_joint_support n μ P signal truth J
  obtain ⟨τ,T,C,E,H⟩:=first_reveal_nonanticipation signal n terminal
  obtain ⟨σ,S,Q,R,B⟩:=grid_witness_policy μ (fun x=>(P x).le) M n signal truth terminal correct
    (grid_joint_reveal n μ P signal truth J)
  have Eq:τ=σ:=by
    funext x
    apply le_antisymm
    · exact (E (σ x) x).2 ⟨σ x,le_rfl,by rw [Q x];have L: (truth x).val<2:=(truth x).isLt;omega⟩
    · exact R (τ x) x (C x)
  exact ⟨τ,T,H,fun x=>correct _ x (C x),by rw [Eq];exact B⟩

#print axioms grid_joint_support
#print axioms grid_joint_reveal
#print axioms first_reveal_nonanticipation
#print axioms grid_joint_sharp
end
end DecisionStoppingTiming.Horizon
