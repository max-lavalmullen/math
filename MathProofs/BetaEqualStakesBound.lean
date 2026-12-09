import MathProofs.BetaBelowMean
import MathProofs.BetaBinomialTransfer

/-! Kernel proof of the complete quantified equal-stakes bound from Theorem 2. -/
namespace BetaTails
open Set
noncomputable section

theorem integral_reciprocal_envelope {M b j : ℕ} {p : ℝ}
    (hM : 2 ≤ M) (hb : 0 < b) (hj : 0 < j) (hMb : b ≤ M) (hbM : M ≤ b+1)
    (hp : 0 ≤ p) (hpb : p ≤ 1/(M:ℝ)) :
    binomialUpperTail (b+M*(j-1)) j p ≤ binomialUpperTail b 1 p := by
  let n := b+M*(j-1)
  let A : ℝ := (M:ℝ)-1
  let δ : ℝ := (b:ℝ)+1-M
  have hM' : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hδ : 0 ≤ δ := by
    have H : (M:ℝ) ≤ (b:ℝ)+1 := by exact_mod_cast hbM
    dsimp [δ]
    linarith
  have hn' : (n:ℝ) = (b:ℝ)+M*((j:ℝ)-1) := by simp [n,Nat.cast_sub (show 1 ≤ j from hj)]
  have hjM : j-1 ≤ M*(j-1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (j-1) (show 1 ≤ M by omega)
  have hjn : j ≤ n := by dsimp [n]; omega
  have hnb : b-1 ≤ n-j := by dsimp [n]; omega
  have hP : 1/(M:ℝ) ≤ 1 := (div_le_one (by linarith : (0:ℝ)<M)).2 (by linarith)
  have hen : ((n:ℝ)-b)*(1/(M:ℝ)) = (j:ℝ)-1 := by
    rw [hn']
    field_simp [show (M:ℝ) ≠ 0 by linarith]
  apply binomial_envelope_transfer hj hb hnb hjn hp hpb hP hen
  rcases Nat.eq_or_lt_of_le hj with h | h
  · have he : j = 1 := h.symm
    subst j
    simp [n]
  have hjR : (1:ℝ)<j := by exact_mod_cast h
  have hmean : referenceMean A = 1/(M:ℝ) := by unfold referenceMean A; ring_nf
  have H := shifted_mean_cdf_weak hA hδ zero_lt_one hjR
  rw [hmean] at H
  rw [binomialUpperTail_eq_betaCDF hj hjn,binomialUpperTail_eq_betaCDF Nat.zero_lt_one hb]
  have hL : (((n-j : ℕ):ℝ)+1) = A*j+δ := by
    rw [Nat.cast_sub hjn,hn']
    unfold A δ
    ring
  have hR : (((b-1 : ℕ):ℝ)+1) = A*1+δ := by
    rw [Nat.cast_sub hb,Nat.cast_one]
    unfold A δ
    ring
  rw [hL,hR]
  simpa only [Nat.cast_one] using H

theorem published_equal_stakes_bound : PublishedEqualStakesBound := by
  intro t p j N ht ht₁ hp hp₁ hj hN hpN htN
  let b : ℕ := ⌊(1:ℝ)/t⌋₊
  let m : ℕ := ⌊(j:ℝ)/t⌋₊
  change binomialUpperTail m j p ≤ 1 - (1-p)^b
  by_cases hT : t = 1
  · subst t
    simpa [b,m] using equalStakesThresholdOne j p hj hp hp₁
  have hb : 0 < b := by
    have H : (1:ℝ) ≤ 1/t := (le_div_iff₀ ht).2 (by simpa using ht₁)
    exact (Nat.le_floor_iff (by positivity)).2 (by simpa using H)
  have hjm : j ≤ m := by
    apply (Nat.le_floor_iff (by positivity)).2
    exact (le_div_iff₀ ht).2 (by nlinarith [show (0:ℝ) ≤ j by positivity])
  rw [← binomialUpperTail_one_success hb]
  rcases equalStakesEnvelope t p j N ht hN hj hpN htN with ⟨hbN,htN',hm⟩ | ⟨hbN,hm,hpE⟩
  · change b = N at hbN
    change m = N*j at hm
    have hN' : 2 ≤ N := by
      by_contra! h
      have hN₁ : N = 1 := by omega
      exact hT (by simpa [hN₁] using htN')
    have he : m = b+N*(j-1) := by
      rw [hm,hbN]
      have hje : j = j-1+1 := by omega
      conv_lhs => rw [hje,mul_add,mul_one]
      omega
    rw [he]
    exact integral_reciprocal_envelope hN' hb hj hbN.le (by omega) hp hpN
  · change m < (b+1)*j at hm
    change p ≤ 1/((b+1:ℕ):ℝ) at hpE
    have hm' : m ≤ b+(b+1)*(j-1) := by
      have hje : j = j-1+1 := by omega
      conv at hm => rhs; rw [hje,mul_add,mul_one]
      omega
    exact (binomialUpperTail_trial_mono hj hjm hm' hp hp₁).trans
      (integral_reciprocal_envelope (M := b+1) (by omega) hb hj (by omega) le_rfl hp hpE)

#print axioms integral_reciprocal_envelope
#print axioms published_equal_stakes_bound
end
end BetaTails
