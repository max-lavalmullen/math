import MathProofs.DecisionStoppingErasedHighPrimal
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice
noncomputable section
variable {n m d q : ℕ}

theorem noisy_weighted_dual {U : Type} [Fintype U] (r p : ℝ) (R : 1 ≤ r) (P : 0 ≤ p) (PU : p ≤ 1)
    (M : m ≤ n) (H : d ≤ n-m)
    (π : U→ℝ) (E : U→Fin (n+1)→Fin (m+1)→ℝ) (B : U→Fin (m+1)→ℝ)
    (D : U→Fin (m+1)→Fin (n+1)→ℝ)
    (PN : ∀ u,0 ≤ π u) (PS : ∑ u,π u=1)
    (EN : ∀ u k z,0 ≤ E u k z) (ES : ∀ u k,∑ z,E u k z=1)
    (BN : ∀ u z,0 ≤ B u z) (BS : ∀ u,∑ z,B u z=1)
    (DN : ∀ u z j,0 ≤ D u z j) (DS : ∀ u z,∑ j,D u z j=1) :
    ∃ k,1-weightedGain r p (m+1) (n+1-d) d ≤ ∑ u,π u*noisyRisk r 1 p (E u) (B u) (D u) k := by
  have H' : d ≤ n+1 := by omega
  obtain ⟨CP,QN,QS,QC,QH⟩ := capped_prior_cert (n:=n) r R d H'
  obtain ⟨k,hk⟩ := noisy_capped_dual r p (r^d/cappedSum r d (n+1)) (1/cappedSum r d (n+1)) R P PU
    (div_nonneg (pow_nonneg (by linarith) _) CP.le) (cappedPrior r d) QN QS QC QH π E B D PN PS EN ES BN BS DN DS
  refine ⟨k,?_⟩
  have Z : cappedSum r d (n+1)=geoPrefix r d+((n+1-d:ℕ):ℝ)*r^d := by
    have K : d+(n+1-d)=n+1 := by omega
    conv_lhs => rw [←K]
    exact capped_sum_split r d (n+1-d)
  have G : p*(m:ℝ)*(r^d/cappedSum r d (n+1))+1/cappedSum r d (n+1)=weightedGain r p (m+1) (n+1-d) d := by
    unfold weightedGain
    rw [Z];push_cast
    rw [show (m:ℝ)+1-1=(m:ℝ) by ring,←mul_div_assoc,←add_div]
    congr 1;ring
  rw [←G];exact hk

theorem weighted_gain_strict (r p : ℝ) (R : 1 ≤ r) (P : 0 ≤ p) (PU : p ≤ 1)
    (M t d : ℕ) (M0 : 0 < M) (Mt : M ≤ t) (H : M < t+d) :
    weightedGain r p M t d<1 := by
  have RP : 0 < r := by linarith
  have T : 0 < (t:ℝ) := by exact_mod_cast (lt_of_lt_of_le M0 Mt)
  have D : 0 < (t:ℝ)*r^d+geoPrefix r d := add_pos_of_pos_of_nonneg (mul_pos T (pow_pos RP _)) (geoPrefix_nonneg r RP.le d)
  have AM : (1:ℝ)≤M := by exact_mod_cast (show 1 ≤ M by omega)
  have U : p*((M:ℝ)-1)≤(M:ℝ)-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr PU) (sub_nonneg.mpr AM)]
  have S := plateau_gain_lt_one r R M t d Mt M0 H
  unfold weightedGain plateauGain at *
  exact (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr U) (pow_nonneg RP.le d)]) D.le).trans_lt S

theorem weighted_high_exact (r p : ℝ) (R : 1 ≤ r) (P : 0 < p) (PU : p ≤ 1)
    (H : m ≤ q) (M : 0 < m) (HN : m < q+d)
    (Z0 : 0 ≤ weightedFirst r p (m+1) (q+1) d)
    (ZG : weightedFirst r p (m+1) (q+1) d ≤ weightedGain r p (m+1) (q+1) d)
    (GP : weightedGain r p (m+1) (q+1) d ≤ p) :
    ∃ (π : PlateauSeed q d→ℝ) (E : PlateauSeed q d→Fin (q+d+1)→Fin (m+1)→ℝ)
      (B : PlateauSeed q d→Fin (m+1)→ℝ) (D : PlateauSeed q d→Fin (m+1)→Fin (q+d+1)→ℝ),
      (∀ u,0 ≤ π u)∧(∑ u,π u=1)∧(∀ u k z,0 ≤ E u k z)∧(∀ u k,∑ z,E u k z=1)∧
      (∀ u z,0 ≤ B u z)∧(∀ u,∑ z,B u z=1)∧(∀ u z k,0 ≤ D u z k)∧(∀ u z,∑ j,D u z j=1)∧
      ∀ k, (∑ u,π u*noisyRisk r 1 p (E u) (B u) (D u) k)=1-weightedGain r p (m+1) (q+1) d := by
  let g:=weightedGain r p (m+1) (q+1) d
  let z:=weightedFirst r p (m+1) (q+1) d
  obtain ⟨G,_,_,_,F,_⟩ := weighted_properties r p R P.le PU (m+1) (q+1) d (by omega) (by omega)
  have G1 : g < 1 := weighted_gain_strict r p R P.le PU (m+1) (q+1) d (by omega) (by omega) (by omega)
  have E : ((q+1:ℕ):ℝ)*g=p*m+z := by dsimp [z,weightedFirst,g];push_cast;ring
  exact weighted_primal r p g z R P PU G.le GP Z0 ZG (lt_of_le_of_lt ZG G1) H M E F

#print axioms noisy_weighted_dual
#print axioms weighted_high_exact
end
end DecisionStoppingErasedAdvice
