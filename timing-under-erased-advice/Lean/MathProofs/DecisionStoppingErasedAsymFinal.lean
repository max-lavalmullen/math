import MathProofs.DecisionStoppingErasedLowExact
import MathProofs.DecisionStoppingErasedPhase
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice
noncomputable section
def FeasibleErased {U : Type} [Fintype U] {n m : ℕ} (π : U→ℝ)
    (E : U→Fin (n+1)→Fin (m+1)→ℝ) (B : U→Fin (m+1)→ℝ)
    (D : U→Fin (m+1)→Fin (n+1)→ℝ) : Prop :=
  (∀ u,0≤π u)∧(∑ u,π u=1)∧(∀ u k z,0≤E u k z)∧(∀ u k,∑ z,E u k z=1)∧
  (∀ u z,0≤B u z)∧(∀ u,∑ z,B u z=1)∧(∀ u z k,0≤D u z k)∧(∀ u z,∑ k,D u z k=1)

def ErasedExact (r p : ℝ) (n m : ℕ) (g : ℝ) : Prop :=
  (∀ (U : Type) [Fintype U] (π : U→ℝ) (E : U→Fin (n+1)→Fin (m+1)→ℝ)
      (B : U→Fin (m+1)→ℝ) (D : U→Fin (m+1)→Fin (n+1)→ℝ),
      FeasibleErased π E B D → ∃ k,1-g≤∑ u,π u*noisyRisk r 1 p (E u) (B u) (D u) k) ∧
  (∃ (U : Type) (FU : Fintype U) (π : U→ℝ) (E : U→Fin (n+1)→Fin (m+1)→ℝ)
      (B : U→Fin (m+1)→ℝ) (D : U→Fin (m+1)→Fin (n+1)→ℝ),
      @FeasibleErased U FU n m π E B D ∧ ∀ k, (@Finset.univ U FU).sum (fun u=>π u*noisyRisk r 1 p (E u) (B u) (D u) k)=1-g)

theorem erased_low_exact (r p : ℝ) (R : 1≤r) (P : 0≤p) (PU : p < 1)
    (n m : ℕ) (MN : m≤n) (H : p*geoPrefix r (n+1-m)≤1) :
    ErasedExact r p n m (lowGain r p m (n+1-m)) := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le MN
  subst n
  rw [show m+l+1-m=l+1 by omega] at H ⊢
  constructor
  · intro U FU π E B D F
    obtain ⟨PN,PS,EN,ES,BN,BS,DN,DS⟩ := F
    simpa [show m+l+1-m=l+1 by omega] using noisy_low_dual r p R P PU.le MN π E B D PN PS EN ES BN BS DN DS
  · obtain ⟨π,E,B,D,PN,PS,EN,ES,BN,BS,DN,DS,K⟩ := noisy_low_achieves (m:=m) (l:=l) r p R P PU H
    exact ⟨_,inferInstance,π,E,B,D,⟨PN,PS,EN,ES,BN,BS,DN,DS⟩,K⟩

theorem erased_high_exact (r p : ℝ) (R : 1≤r) (P : 0 < p) (PU : p≤1)
    (n m d : ℕ) (M : 0 < m) (MN : m < n) (H : d≤n-m)
    (Z0 : 0≤weightedFirst r p (m+1) (n+1-d) d)
    (ZG : weightedFirst r p (m+1) (n+1-d) d≤weightedGain r p (m+1) (n+1-d) d)
    (GP : weightedGain r p (m+1) (n+1-d) d≤p) :
    ErasedExact r p n m (weightedGain r p (m+1) (n+1-d) d) := by
  constructor
  · intro U FU π E B D F
    obtain ⟨PN,PS,EN,ES,BN,BS,DN,DS⟩ := F
    exact noisy_weighted_dual r p R P.le PU MN.le H π E B D PN PS EN ES BN BS DN DS
  · let q:=n-d
    have N : q+d=n := by dsimp [q];omega
    have K : q+1=n+1-d := by dsimp [q];omega
    rw [←K] at Z0 ZG GP
    obtain ⟨π,E,B,D,PN,PS,EN,ES,BN,BS,DN,DS,V⟩ :=
      weighted_high_exact (q:=q) (d:=d) r p R P PU (by dsimp [q];omega : m≤q) M (by omega) Z0 ZG GP
    rw [←K,←N]
    exact ⟨_,inferInstance,π,E,B,D,⟨PN,PS,EN,ES,BN,BS,DN,DS⟩,V⟩

theorem erased_asymmetric_two_regimes (r p : ℝ) (R : 1≤r) (P : 0≤p) (PU : p < 1)
    (n m : ℕ) (M : 0 < m) (MN : m < n) :
    (p*geoPrefix r (n+1-m)≤1 → ErasedExact r p n m (lowGain r p m (n+1-m))) ∧
    (1≤p*geoPrefix r (n+1-m) → ∃ d≤n-m,ErasedExact r p n m (weightedGain r p (m+1) (n+1-d) d)) := by
  refine ⟨erased_low_exact r p R P PU n m MN.le,fun H=>?_⟩
  have PP : 0 < p := by by_contra! C;have J : p=0:=le_antisymm C P;rw [J,zero_mul] at H;norm_num at H
  have A := weighted_plateau_exists r p R PP PU.le (n+1) (m+1) (by omega) (by omega)
  rw [show n+1-(m+1)=n-m by omega,show n-m+1=n+1-m by omega] at A
  obtain ⟨d,HD,Z0,ZG,GP⟩ := A H
  exact ⟨d,HD,erased_high_exact r p R PP PU.le n m d M MN HD Z0 ZG GP⟩

#print axioms erased_low_exact
#print axioms erased_high_exact
#print axioms erased_asymmetric_two_regimes
end
end DecisionStoppingErasedAdvice
