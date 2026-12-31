import MathProofs.DecisionStoppingErasedExact
import MathProofs.DecisionStoppingErasedShared
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice DecisionStoppingPathwiseTransfer DecisionStoppingObedienceCliff
noncomputable section
variable {n m : ℕ}

def noisyRisk (a b p : ℝ) (E : Fin (n+1)→Fin (m+1)→ℝ)
    (B : Fin (m+1)→ℝ) (D : Fin (m+1)→Fin (n+1)→ℝ) (k : Fin (n+1)) :=
  p*privateRisk a b E D k+(1-p)*privateRisk a b (fun _=>B) D k

theorem noisy_symmetric_identity (c p : ℝ) (E : Fin (n+1)→Fin (m+1)→ℝ)
    (B : Fin (m+1)→ℝ) (D : Fin (m+1)→Fin (n+1)→ℝ)
    (ES : ∀ k,∑ z,E k z=1) (BS : ∑ z,B z=1) (DS : ∀ z,∑ k,D z k=1) (k : Fin (n+1)) :
    noisyRisk c c p E B D k=c*(1-noisyCorrect p E B D k) := by
  unfold noisyRisk noisyCorrect erasedCorrect correct
  rw [symmetric_risk c E D ES DS,symmetric_risk c (fun _=>B) D (fun _=>BS) DS]
  unfold correct;ring

theorem noisy_advised_reward (a b p : ℝ) (E : Fin (n+1)→Fin (m+1)→ℝ)
    (B : Fin (m+1)→ℝ) (D : Fin (m+1)→Fin (n+1)→ℝ)
    (Q : Fin (n+1)→Fin (m+1)→Fin (n+1)→(Fin 2×Fin 2)→Fin 7→ℝ)
    (ES : ∀ k,∑ z,E k z=1) (BS : ∑ z,B z=1) (DS : ∀ z,∑ j,D z j=1)
    (QN : ∀ k z j t v,0 ≤ Q k z j t v) (QS : ∀ k z j t,∑ v,Q k z j t v=1)
    (O : ∀ k z j t v,0 < Q k z j t v→∀ v',phaseReceiver k j t v'≤phaseReceiver k j t v)
    (k : Fin (n+1)) :
    p*advisedReward a b E D Q k+(1-p)*advisedReward a b (fun _=>B) D Q k=1-noisyRisk a b p E B D k := by
  rw [advised_reward_exact a b E D Q ES DS QN QS O,advised_reward_exact a b (fun _=>B) D Q (fun _=>BS) DS QN QS O]
  unfold noisyRisk;ring

theorem single_date_prior_lower (r h : ℝ) (R : 1 ≤ r)
    (q : Fin (n+1)→ℝ) (QS : ∑ k,q k=1)
    (QH : ∀ l,q l-(r-1)*tailMass q l≤h) (j : Fin (n+1)) :
    1-h≤∑ k,q k*feeGame r 1 j k := by
  classical
  have T (k : Fin (n+1)) : feeGame r 1 j k=1-(if k=j then 1 else 0)+(r-1)*(if j < k then 1 else 0) := by
    unfold feeGame
    rcases lt_trichotomy j k with h|h|h
    · simp [h,ne_of_gt h]
    · subst j;simp
    · simp [h,(ne_of_lt h),not_lt.mpr h.le]
  simp_rw [T,mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,QS]
  have V : (∑ k,q k*(if k=j then 1 else 0))=q j := by simp
  rw [V]
  have Y (k : Fin (n+1)) : q k*((r-1)*(if j < k then 1 else 0))=(r-1)*(if j < k then q k else 0) := by split <;> simp <;> ring
  simp_rw [Y,←mul_sum]
  have W:=QH j
  unfold tailMass at W
  linarith only [W]

theorem erased_prior_lower (r h : ℝ) (R : 1 ≤ r)
    (q : Fin (n+1)→ℝ) (QS : ∑ k,q k=1)
    (QH : ∀ l,q l-(r-1)*tailMass q l≤h)
    (B : Fin (m+1)→ℝ) (D : Fin (m+1)→Fin (n+1)→ℝ)
    (BN : ∀ z,0 ≤ B z) (BS : ∑ z,B z=1) (DN : ∀ z j,0 ≤ D z j) (DS : ∀ z,∑ j,D z j=1) :
    1-h≤∑ k,q k*privateRisk r 1 (fun _=>B) D k := by
  unfold privateRisk dateRisk
  calc
    1-h = ∑ z,B z*(∑ j,D z j*(1-h)) := by simp_rw [←sum_mul,DS,one_mul];rw [←sum_mul,BS,one_mul]
    _ ≤ ∑ z,B z*(∑ j,D z j*(∑ k,q k*feeGame r 1 j k)) :=
      sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (single_date_prior_lower r h R q QS QH j) (DN z j)) (BN z)
    _ = _ := by
      simp_rw [mul_sum]
      calc
        _ = ∑ z,∑ k : Fin (n+1),∑ j : Fin (n+1),B z*(D z j*(q k*feeGame r 1 j k)) := by
          apply sum_congr rfl;intro z _;rw [sum_comm]
        _ = ∑ k : Fin (n+1),∑ z,∑ j : Fin (n+1),B z*(D z j*(q k*feeGame r 1 j k)) := by rw [sum_comm]
        _ = _ := by apply sum_congr rfl;intro k _;apply sum_congr rfl;intro z _;apply sum_congr rfl;intro j _;ring

/-- The same capped geometric prior bounds the revealed and erased branches.
The codebook term costs p times the number of additional symbols. -/
theorem noisy_capped_dual {U : Type} [Fintype U] (r p c h : ℝ) (R : 1 ≤ r) (P : 0 ≤ p) (PU : p ≤ 1) (C : 0 ≤ c)
    (q : Fin (n+1)→ℝ) (QN : ∀ k,0 ≤ q k) (QS : ∑ k,q k=1)
    (QC : ∀ k,q k≤c) (QH : ∀ l,q l-(r-1)*tailMass q l≤h)
    (π : U→ℝ) (E : U→Fin (n+1)→Fin (m+1)→ℝ) (B : U→Fin (m+1)→ℝ)
    (D : U→Fin (m+1)→Fin (n+1)→ℝ)
    (PN : ∀ u,0 ≤ π u) (PS : ∑ u,π u=1)
    (EN : ∀ u k z,0 ≤ E u k z) (ES : ∀ u k,∑ z,E u k z=1)
    (BN : ∀ u z,0 ≤ B u z) (BS : ∀ u,∑ z,B u z=1)
    (DN : ∀ u z j,0 ≤ D u z j) (DS : ∀ u z,∑ j,D u z j=1) :
    ∃ k,1-(p*m*c+h) ≤ ∑ u,π u*noisyRisk r 1 p (E u) (B u) (D u) k := by
  classical
  let v := 1-(p*m*c+h)
  have L (u : U) : v ≤ ∑ k,q k*noisyRisk r 1 p (E u) (B u) (D u) k := by
    obtain ⟨e,d,H⟩ := bayes_derandomize r 1 q QN (E u) (D u) (EN u) (ES u) (DN u) (DS u)
    have A := (pure_book_gain_bound r c h R C q QN QS QC QH e d).trans H
    have Z := erased_prior_lower r h R q QS QH (B u) (D u) (BN u) (BS u) (DN u) (DS u)
    have T := add_le_add (mul_le_mul_of_nonneg_left A P) (mul_le_mul_of_nonneg_left Z (sub_nonneg.mpr PU))
    unfold noisyRisk
    calc
      v = p*(1-((m:ℝ)*c+h))+(1-p)*(1-h) := by unfold v;ring
      _ ≤ _ := T
      _ = _ := by simp_rw [mul_sum,mul_add,sum_add_distrib];congr 1 <;> apply sum_congr rfl <;> intro k _ <;> ring
  have T : v ≤ ∑ k,q k*(∑ u,π u*noisyRisk r 1 p (E u) (B u) (D u) k) := by
    calc
      v=∑ u,π u*v := by rw [←sum_mul,PS,one_mul]
      _ ≤ ∑ u,π u*(∑ k,q k*noisyRisk r 1 p (E u) (B u) (D u) k) := sum_le_sum fun u _=>mul_le_mul_of_nonneg_left (L u) (PN u)
      _ = _ := by simp_rw [mul_sum];rw [sum_comm];apply sum_congr rfl;intro k _;apply sum_congr rfl;intro u _;ring
  by_contra! X
  obtain ⟨k,hk⟩ : ∃ k,0 < q k := by
    by_contra! J;have W : ∑ k,q k≤0 := sum_nonpos fun k _=>J k
    linarith
  have W : (∑ k,q k*(∑ u,π u*noisyRisk r 1 p (E u) (B u) (D u) k)) < ∑ k,q k*v := by
    apply sum_lt_sum
    · intro j _;exact mul_le_mul_of_nonneg_left (X j).le (QN j)
    · exact ⟨k,mem_univ _,mul_lt_mul_of_pos_left (X k) hk⟩
  rw [←sum_mul,QS,one_mul] at W
  exact (not_lt_of_ge T) W

#print axioms noisy_symmetric_identity
#print axioms noisy_advised_reward
#print axioms erased_prior_lower
#print axioms noisy_capped_dual
end
end DecisionStoppingErasedAdvice
