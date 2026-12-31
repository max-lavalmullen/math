import MathProofs.DecisionStoppingTimingHorizonSharp
import MathProofs.DecisionStoppingTimingPrefix
namespace DecisionStoppingTiming.Horizon
open Finset DecisionStoppingTiming.General
noncomputable section

def gridReveal (n k:ℕ):ℝ := ((min k n:ℕ)+1:ℝ)/(n+1)
def gridMarginal (n k:ℕ) (s:Fin 2) (x:Fin 3):ℝ:=
  if x=2 then (1-gridReveal n k)/2 else if (x=0 ∧ s=0) ∨ (x=1 ∧ s=1) then gridReveal n k/2 else 0
def gridDelay (n k:ℕ):ℝ:= (min k n:ℕ)/(2*((n:ℝ)+1))

theorem gridReveal_bounds (n k:ℕ):0≤gridReveal n k ∧ gridReveal n k≤1:=by
  unfold gridReveal
  constructor
  · positivity
  · apply (div_le_one (by positivity:0<(n:ℝ)+1)).mpr
    have H:((min k n:ℕ):ℝ)≤n:=by exact_mod_cast min_le_right k n
    linarith

theorem grid_marginal_nonneg (n k:ℕ) (s:Fin 2) (x:Fin 3):0≤gridMarginal n k s x:=by
  unfold gridMarginal
  split_ifs <;> linarith [ (gridReveal_bounds n k).1,(gridReveal_bounds n k).2]

theorem grid_marginal_total (n k:ℕ) (s:Fin 2):mass (gridMarginal n k s)=1/2:=by
  fin_cases s <;> simp [mass,Fin.sum_univ_three,gridMarginal] <;> ring

theorem grid_benchmark (n k:ℕ):
    bayes (gridMarginal n k 0) (gridMarginal n k 1)-gridDelay n k=1/2+1/(2*((n:ℝ)+1)):=by
  have Q:=gridReveal_bounds n k
  simp [bayes,Fin.sum_univ_three,gridMarginal,max_eq_left (show 0≤gridReveal n k/2 by linarith [Q.1]),max_eq_right (show 0≤gridReveal n k/2 by linarith [Q.1])]
  unfold gridDelay gridReveal
  field_simp [show (n:ℝ)+1≠0 by positivity]
  <;> ring

/-- Construct the actual first-reveal stopping rule for any trajectory law
with terminal revelation and the fixed increasing reveal probabilities. -/
theorem grid_witness_policy {Ω:Type*} [Fintype Ω] (μ:Ω→ℝ) (P:∀ x,0≤μ x)
    (M:∑ x,μ x=1) (n:ℕ) (signal:ℕ→Ω→Fin 3) (truth:Ω→Fin 2)
    (terminal:∀ x,(signal n x).val≠2)
    (correct:∀ k x,(signal k x).val≠2→(signal k x).val=(truth x).val)
    (F:∀ k,k<n→(∑ x,if (signal k x).val≠2 then μ x else 0)=((k:ℝ)+1)/(n+1)):
    ∃ τ:Ω→ℕ,(∀ x,τ x≤n) ∧ (∀ x,(signal (τ x) x).val=(truth x).val) ∧
      (∀ k x,(signal k x).val≠2→τ x≤k) ∧
      (1:ℝ)-(∑ k ∈ range (n+1),gridDelay n k*(∑ x,if τ x=k then μ x else 0))-
          (1/2+1/(2*((n:ℝ)+1)))≥(n:ℝ)/(4*((n:ℝ)+1)):=by
  let τ:Ω→ℕ:=fun x=>Nat.find (show ∃ k,(signal k x).val≠2 from ⟨n,terminal x⟩)
  have R (k:ℕ) (x:Ω) (H:(signal k x).val≠2):τ x≤k:=Nat.find_min' _ H
  have T:∀ x,τ x≤n:=fun x=>R n x (terminal x)
  have C:∀ x,(signal (τ x) x).val=(truth x).val:=fun x=>correct _ x (Nat.find_spec (show ∃ k,(signal k x).val≠2 from ⟨n,terminal x⟩))
  refine ⟨τ,T,C,R,?_⟩
  have Z:=arbitrary_coupling_reveal_cost μ P M τ (fun k x=>(signal k x).val≠2) n T R F
  have E:(∑ k ∈ range (n+1),gridDelay n k*(∑ x,if τ x=k then μ x else 0))=
      (∑ k ∈ range (n+1),(k:ℝ)/(n+1)*(∑ x,if τ x=k then μ x else 0))/2:=by
    rw [sum_div]
    apply sum_congr rfl
    intro k K
    unfold gridDelay
    rw [min_eq_left (show k≤n from Nat.lt_succ_iff.mp (mem_range.mp K))]
    field_simp [show (n:ℝ)+1≠0 by positivity]
    <;> ring <;> simp
  rw [E]
  have RR:(n:ℝ)/(2*(n+1))/2=(n:ℝ)/(4*(n+1)):=by field_simp [show (n:ℝ)+1≠0 by positivity] <;> ring <;> simp
  have BN:(1:ℝ)-(1/2+1/(2*((n:ℝ)+1)))=(n:ℝ)/(2*(n+1)):=by field_simp <;> ring <;> simp
  linarith only [RR,BN,Z]

#print axioms grid_marginal_total
#print axioms grid_benchmark
#print axioms grid_witness_policy
end
end DecisionStoppingTiming.Horizon
