import MathProofs.DecisionStoppingErasedAsymFinal
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice
noncomputable section

theorem erased_weighted_gain_minimal (r p : ℝ) (R : 1≤r) (P : 0≤p) (PU : p≤1)
    {n m d : ℕ} (MN : m≤n) (EX : ErasedExact r p n m (weightedGain r p (m+1) (n+1-d) d)) :
    ∀ e≤n-m,weightedGain r p (m+1) (n+1-d) d≤weightedGain r p (m+1) (n+1-e) e := by
  intro e he
  obtain ⟨U,I,π,E,B,D,F,K⟩ := EX.2
  letI := I
  obtain ⟨PN,PS,EN,ES,BN,BS,DN,DS⟩ := F
  obtain ⟨k,hk⟩ := noisy_weighted_dual r p R P PU MN he π E B D PN PS EN ES BN BS DN DS
  have V:=K k
  linarith only [hk,V]

theorem erased_phase_minimum (r p : ℝ) (R : 1≤r) (P : 0≤p) (PU : p < 1)
    (n m : ℕ) (M : 0 < m) (MN : m < n) :
    (p*geoPrefix r (n+1-m)≤1 → ErasedExact r p n m (lowGain r p m (n+1-m))) ∧
    (1≤p*geoPrefix r (n+1-m) → ∃ d≤n-m,
      ErasedExact r p n m (weightedGain r p (m+1) (n+1-d) d) ∧
      (∀ e≤n-m,weightedGain r p (m+1) (n+1-d) d≤weightedGain r p (m+1) (n+1-e) e)) := by
  obtain ⟨L,H⟩ := erased_asymmetric_two_regimes r p R P PU n m M MN
  refine ⟨L,fun Reg=>?_⟩
  obtain ⟨d,HD,EX⟩ := H Reg
  exact ⟨d,HD,EX,erased_weighted_gain_minimal r p R P PU.le MN.le EX⟩

#print axioms erased_weighted_gain_minimal
#print axioms erased_phase_minimum
end
end DecisionStoppingErasedAdvice
