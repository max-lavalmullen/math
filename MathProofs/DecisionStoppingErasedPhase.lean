import MathProofs.DecisionStoppingErasedLowPrior
import MathProofs.DecisionStoppingErasedHighExact
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice
noncomputable section
theorem erased_phase_agreement (r p : ℝ) (R : 1≤r) (P : 0≤p) (m l : ℕ)
    (H : p*geoPrefix r (l+1)=1) :
    lowGain r p m (l+1)=p ∧ weightedGain r p (m+1) (m+1) l=p := by
  have D : 0 < geoPrefix r (l+1+m) := by
    have A:=geoPrefix_succ_ge_one r (by linarith : 0≤r) (l+m)
    rw [show l+1+m=l+m+1 by omega];linarith
  have V : 0 < ((m+1:ℕ):ℝ)*r^l+geoPrefix r l :=
    add_pos_of_pos_of_nonneg (mul_pos (by positivity) (pow_pos (by linarith) _)) (geoPrefix_nonneg r (by linarith) _)
  constructor
  · unfold lowGain
    apply (div_eq_iff D.ne').2
    rw [geoPrefix_add]
    nlinarith only [H]
  · unfold weightedGain
    apply (div_eq_iff V.ne').2
    rw [geoPrefix_succ] at H
    push_cast
    nlinarith only [H]

theorem erased_high_regime (r p : ℝ) (R : 1≤r) (P : 0 < p) (PU : p≤1)
    {m l : ℕ} (M : 0 < m) (L : 0 < l) (H : 1≤p*geoPrefix r (l+1)) :
    ∃ d≤l, 0≤weightedFirst r p (m+1) (m+l+1-d) d ∧
      weightedFirst r p (m+1) (m+l+1-d) d≤weightedGain r p (m+1) (m+l+1-d) d ∧
      weightedGain r p (m+1) (m+l+1-d) d≤p := by
  have A := weighted_plateau_exists r p R P PU (m+l+1) (m+1) (by omega) (by omega)
  rw [show m+l+1-(m+1)=l by omega] at A
  exact A H

#print axioms erased_phase_agreement
#print axioms erased_high_regime
end
end DecisionStoppingErasedAdvice
