import MathProofs.DecisionStoppingErasedMin
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice
noncomputable section

theorem erased_interior_all_p (r p : ℝ) (R : 1≤r) (P : 0≤p) (PU : p≤1)
    (n m : ℕ) (M : 0 < m) (MN : m < n) :
    (p*geoPrefix r (n+1-m)≤1 → ErasedExact r p n m (lowGain r p m (n+1-m))) ∧
    (1≤p*geoPrefix r (n+1-m) → ∃ d≤n-m,
      ErasedExact r p n m (weightedGain r p (m+1) (n+1-d) d) ∧
      (∀ e≤n-m,weightedGain r p (m+1) (n+1-d) d≤weightedGain r p (m+1) (n+1-e) e)) := by
  by_cases h : p < 1
  · exact erased_phase_minimum r p R P h n m M MN
  have PP : p=1 := le_antisymm PU (le_of_not_gt h)
  have S : 2≤geoPrefix r (n+1-m) := by
    have A:=geoPrefix_le r (by linarith : 0≤r) (by omega : 2≤n+1-m)
    norm_num [geoPrefix,Finset.sum_range_succ] at A
    unfold geoPrefix
    linarith
  refine ⟨fun H=>?_,fun Reg=>?_⟩
  · rw [PP,one_mul] at H;linarith
  · have A := weighted_plateau_exists r p R (by linarith) PU (n+1) (m+1) (by omega) (by omega)
    rw [show n+1-(m+1)=n-m by omega,show n-m+1=n+1-m by omega] at A
    obtain ⟨d,HD,Z0,ZG,GP⟩:=A Reg
    have EX:=erased_high_exact r p R (by linarith) PU n m d M MN HD Z0 ZG GP
    exact ⟨d,HD,EX,erased_weighted_gain_minimal r p R P PU MN.le EX⟩

#print axioms erased_interior_all_p
end
end DecisionStoppingErasedAdvice
