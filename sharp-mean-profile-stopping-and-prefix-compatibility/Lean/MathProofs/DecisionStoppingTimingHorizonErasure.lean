import MathProofs.DecisionStoppingTimingHorizonGridJoint
import MathProofs.DecisionStoppingTimingHorizonVectorSharp
namespace DecisionStoppingTiming.Horizon
open Finset DecisionStoppingTiming.General
noncomputable section

def eraseMass (r:ℝ) (s:Fin 2) (x:Fin 3):ℝ:=
  if x=2 then (1-r)/2 else if (x=0 ∧ s=0) ∨ (x=1 ∧ s=1) then r/2 else 0

theorem erase_nonneg (r:ℝ) (R:0≤r ∧ r≤1) (s:Fin 2) (x:Fin 3):0≤eraseMass r s x:=by
  unfold eraseMass;split_ifs <;> linarith [R.1,R.2]

theorem erase_mass (r:ℝ) (s:Fin 2):mass (eraseMass r s)=1/2:=by
  fin_cases s <;> simp [mass,Fin.sum_univ_three,eraseMass] <;> ring

theorem erase_bayes (r:ℝ) (R:0≤r):bayes (eraseMass r 0) (eraseMass r 1)=(1+r)/2:=by
  simp [bayes,Fin.sum_univ_three,eraseMass,max_eq_left (show 0≤r/2 by linarith),max_eq_right (show 0≤r/2 by linarith)]
  ring

def revealCurve (d:ℕ→ℝ) (m k:ℕ):ℝ:=1-d m+d (min k m)
theorem revealCurve_bounds (d:ℕ→ℝ) (m:ℕ) (D0:d 0=0) (DM:Monotone d)
    (U:d m≤1) (k:ℕ):0≤revealCurve d m k ∧ revealCurve d m k≤1:=by
  unfold revealCurve
  have A:=DM (Nat.zero_le (min k m));rw [D0] at A
  have B:=DM (min_le_right k m)
  constructor <;> linarith
theorem revealCurve_terminal (d:ℕ→ℝ) (m:ℕ):revealCurve d m m=1:=by
  unfold revealCurve;rw [min_self];ring

/-- Erasure masses realize the best fixed marginal benchmark at each stage
up to the cutoff; later observations may not improve it. -/
theorem erasure_vector_benchmark (d:ℕ→ℝ) (m:ℕ) (D0:d 0=0) (DM:Monotone d)
    (U:d m≤1) (k:ℕ):
    bayes (eraseMass (revealCurve d m k) 0) (eraseMass (revealCurve d m k) 1)-d k/2≤1-d m/2:=by
  rw [erase_bayes _ (revealCurve_bounds d m D0 DM U k).1]
  unfold revealCurve
  have L:=DM (min_le_left k m)
  linarith
theorem erasure_vector_benchmark_at_zero (d:ℕ→ℝ) (m:ℕ) (D0:d 0=0) (DM:Monotone d)
    (U:d m≤1):
    bayes (eraseMass (revealCurve d m 0) 0) (eraseMass (revealCurve d m 0) 1)-d 0/2=1-d m/2:=by
  rw [erase_bayes _ (revealCurve_bounds d m D0 DM U 0).1]
  unfold revealCurve
  rw [zero_min,D0]
  ring
variable {Ω:Type*} [Fintype Ω]
def ErasureJoint (r:ℕ→ℝ) (μ:Ω→ℝ) (signal:ℕ→Ω→Fin 3) (truth:Ω→Fin 2):Prop :=
  ∀ k s v, (∑ x,if truth x=s ∧ signal k x=v then μ x else 0)=eraseMass (r k) s v

theorem erasure_joint_support (r:ℕ→ℝ) (m:ℕ) (μ:Ω→ℝ) (P:∀ x,0<μ x)
    (signal:ℕ→Ω→Fin 3) (truth:Ω→Fin 2) (J:ErasureJoint r μ signal truth) (R:r m=1):
    (∀ x,(signal m x).val≠2) ∧
    (∀ k x,(signal k x).val≠2→(signal k x).val=(truth x).val):=by
  constructor
  · intro x H
    have V:signal m x=2:=Fin.ext H
    have C:=mass_at_atom_le_cell μ (fun z=>(P z).le) signal truth m x
    rw [J,V] at C
    simp [eraseMass,R] at C
    linarith [P x]
  · intro k x H
    by_contra E
    have C:=mass_at_atom_le_cell μ (fun z=>(P z).le) signal truth k x
    rw [J] at C
    have A:signal k x≠2:=fun q=>H (congrArg Fin.val q)
    have B:¬((signal k x=0 ∧ truth x=0) ∨ (signal k x=1 ∧ truth x=1)):=by
      rintro (⟨R,S⟩|⟨R,S⟩) <;> apply E <;> rw [R,S] <;> rfl
    simp [eraseMass,A,B] at C
    linarith [P x]

theorem erasure_joint_reveal (r:ℕ→ℝ) (m:ℕ) (μ:Ω→ℝ) (P:∀ x,0<μ x)
    (signal:ℕ→Ω→Fin 3) (truth:Ω→Fin 2) (J:ErasureJoint r μ signal truth) (R:r m=1)
    (k:ℕ):
    (∑ x,if (signal k x).val≠2 then μ x else 0)=r k:=by
  have C:=(erasure_joint_support r m μ P signal truth J R).2
  have E (x:Ω):(if (signal k x).val≠2 then μ x else 0)=
      (if truth x=0 ∧ signal k x=0 then μ x else 0)+(if truth x=1 ∧ signal k x=1 then μ x else 0):=by
    have A:=C k x
    revert A
    generalize signal k x=z
    generalize truth x=s
    fin_cases z <;> fin_cases s <;> simp
  simp_rw [E]
  rw [sum_add_distrib,J,J]
  simp [eraseMass]

/-- The sharp fixed-cost lower guarantee for every admissible law on
positive-mass trajectories, not merely one chosen correlation. -/
theorem erasure_vector_sharp (d:ℕ→ℝ) (m n:ℕ) (M:m≤n)
    (D0:d 0=0) (DM:∀ k,d k≤d (k+1)) (U:d m≤1)
    (cut:∀ k,m<k→k≤n→1≤d k)
    (μ:Ω→ℝ) (P:∀ x,0<μ x) (Mass:∑ x,μ x=1)
    (signal:ℕ→Ω→Fin 3) (truth:Ω→Fin 2) (J:ErasureJoint (revealCurve d m) μ signal truth):
    ∃ τ:Ω→ℕ,(∀ x,τ x ≤ m) ∧
      (∀ k x y,(∀ i≤k,signal i x=signal i y)→(τ x ≤ k↔τ y ≤ k)) ∧
      (∀ x,(signal (τ x) x).val=(truth x).val) ∧
      (1:ℝ)-(∑ k ∈ range (m+1),d k/2*(∑ x,if τ x=k then μ x else 0))-
        (1-d m/2)≥costVectorBound d n/2:=by
  have MON:Monotone d:=monotone_nat_of_le_succ DM
  have R:=revealCurve_terminal d m
  obtain ⟨terminal,correct⟩:=erasure_joint_support _ m μ P signal truth J R
  obtain ⟨τ,T,C,E,H⟩:=first_reveal_nonanticipation signal m terminal
  let p:ℕ→ℝ:=fun k=>∑ x,if τ x=k then μ x else 0
  have Total:partialMass p m=1:=first_reveal_total μ τ m T Mass
  have F:∀ k,k < m →1-d m+d k≤partialMass p k:=by
    intro k K
    have B:=first_reveal_cdf μ (fun x=>(P x).le) τ (fun k x=>(signal k x).val≠2)
      (fun k x R=>(E k x).2 ⟨k,le_rfl,R⟩) k
    rw [erasure_joint_reveal _ m μ P signal truth J R k] at B
    simpa [revealCurve,min_eq_left K.le,p] using B
  have L:=reveal_vector_cost d p m D0 DM (fun k K=>(MON K).trans U) Total F
  have V:=vector_truncate d m n M cut
  refine ⟨τ,T,H,fun x=>correct _ x (C x),?_⟩
  have Q:(∑ k ∈ range (m+1),d k/2*p k)=(∑ k ∈ range (m+1),d k*p k)/2:=by
    rw [sum_div];apply sum_congr rfl;intro k _;ring
  change 1-(∑ k ∈ range (m+1),d k/2*p k)-(1-d m/2)≥_
  rw [Q,V]
  linarith only [L]

#print axioms erasure_vector_benchmark
#print axioms erasure_vector_benchmark_at_zero
#print axioms erasure_vector_sharp
end
end DecisionStoppingTiming.Horizon
