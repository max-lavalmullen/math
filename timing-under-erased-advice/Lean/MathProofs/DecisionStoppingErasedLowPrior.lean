import MathProofs.DecisionStoppingErasedLowDual
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice
noncomputable section
variable {n m : ℕ}

theorem geometric_capped_value (r : ℝ) (n : ℕ) (k : Fin (n+1)) :
    cappedPrior r n k=r^(n-k.val)/geoPrefix r (n+1) := by
  have H : cappedSum r n (n+1)=geoPrefix r (n+1) := by
    unfold cappedSum geoPrefix
    apply sum_congr rfl;intro i hi
    have I : i ≤ n := by have:=mem_range.mp hi;omega
    simp [cappedGeo,Nat.min_eq_right I]
  unfold cappedPrior
  rw [H]
  unfold cappedGeo
  rw [Nat.min_eq_right (by have:=k.rev.isLt;omega : k.rev.val ≤ n)]
  congr 2; simp [Fin.val_rev]

theorem geometric_capped_antitone (r : ℝ) (R : 1 ≤ r) (n : ℕ) : Antitone (cappedPrior r n : Fin (n+1)→ℝ) := by
  intro i j h
  simp_rw [geometric_capped_value]
  have D : 0 ≤ geoPrefix r (n+1) := geoPrefix_nonneg r (by linarith) _
  apply div_le_div_of_nonneg_right _ D
  exact pow_le_pow_right₀ R (Nat.sub_le_sub_left h _)

theorem geometric_prefix_mass (r : ℝ) (n m : ℕ) (MN : m ≤ n) :
    ∑ k∈prefixSet (n+1) m,cappedPrior r n k =
      r^(n+1-m)*geoPrefix r m/geoPrefix r (n+1) := by
  simp_rw [geometric_capped_value]
  rw [←sum_div]
  congr 1
  have E : (∑ k∈prefixSet (n+1) m,r^(n-k.val))=∑ i∈range m,r^(n-i) := by
    unfold prefixSet
    rw [sum_filter]
    rw [Fin.sum_univ_eq_sum_range (fun i=>if i < m then r^(n-i) else 0)]
    symm
    calc
      _ = ∑ i∈range m, if i < m then r^(n-i) else 0 := by apply sum_congr rfl;intro i hi;rw [if_pos (mem_range.mp hi)]
      _ = _ := sum_subset (range_subset.mpr (by omega)) fun i _ h=>by rw [if_neg (fun hi=>h (mem_range.mpr hi))]
  rw [E,←sum_range_reflect (fun i=>r^(n-i)) m]
  unfold geoPrefix
  rw [mul_sum]
  apply sum_congr rfl;intro i hi
  have X:=mem_range.mp hi
  rw [←pow_add]
  congr 1
  omega

theorem noisy_low_dual {U : Type} [Fintype U] (r p : ℝ) (R : 1 ≤ r) (P : 0 ≤ p) (PU : p ≤ 1) (MN : m ≤ n)
    (π : U→ℝ) (E : U→Fin (n+1)→Fin (m+1)→ℝ) (B : U→Fin (m+1)→ℝ) (D : U→Fin (m+1)→Fin (n+1)→ℝ)
    (PN : ∀ u,0 ≤ π u) (PS : ∑ u,π u=1)
    (EN : ∀ u k z,0 ≤ E u k z) (ES : ∀ u k,∑ z,E u k z=1)
    (BN : ∀ u z,0 ≤ B u z) (BS : ∀ u,∑ z,B u z=1)
    (DN : ∀ u z j,0 ≤ D u z j) (DS : ∀ u z,∑ j,D u z j=1) :
    ∃ k,1-lowGain r p m (n+1-m) ≤ ∑ u,π u*noisyRisk r 1 p (E u) (B u) (D u) k := by
  obtain ⟨CP,QN,QS,QC,QH⟩ := capped_prior_cert (n:=n) r R n (by omega)
  obtain ⟨k, hk⟩ := noisy_prefix_dual r p (1/cappedSum r n (n+1)) R P PU (cappedPrior r n) QN QS
    (geometric_capped_antitone r R n) MN QH π E B D PN PS EN ES BN BS DN DS
  refine ⟨k,?_⟩
  have H : cappedSum r n (n+1)=geoPrefix r (n+1) := by
    unfold cappedSum geoPrefix
    apply sum_congr rfl;intro i hi;have I : i ≤ n := by have:=mem_range.mp hi;omega
    simp [cappedGeo,Nat.min_eq_right I]
  have V : (n+1-m)+m=n+1 := by omega
  rw [geometric_prefix_mass r n m MN,H] at  hk
  unfold lowGain
  rw [V]
  have E : (1+p*r^(n+1-m)*geoPrefix r m)/geoPrefix r (n+1)=
      p*(r^(n+1-m)*geoPrefix r m/geoPrefix r (n+1))+1/geoPrefix r (n+1) := by ring
  rw [E];exact  hk

#print axioms geometric_prefix_mass
#print axioms noisy_low_dual
end
end DecisionStoppingErasedAdvice
