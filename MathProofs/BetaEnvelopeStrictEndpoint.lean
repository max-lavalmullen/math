import MathProofs.BetaEqualStakesBound

/-! Strictness at the reciprocal endpoint, with the exceptional symmetric case. -/
namespace BetaTails
open Set
noncomputable section

theorem binomial_envelope_endpoint_strict {M b j : ℕ}
    (hM : 2 ≤ M) (hb : 0 < b) (hj : 1 < j) (hbM : M ≤ b+1)
    (hstrict : 2 < M ∨ b = M) :
    binomialUpperTail (b+M*(j-1)) j (1/(M:ℝ)) <
      binomialUpperTail b 1 (1/(M:ℝ)) := by
  let n := b+M*(j-1)
  let A : ℝ := (M:ℝ)-1
  let δ : ℝ := (b:ℝ)+1-M
  have hM' : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hjR : (1:ℝ) < j := by exact_mod_cast hj
  have hjp : 0 < j := Nat.zero_lt_one.trans hj
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hδ : 0 ≤ δ := by
    have H : (M:ℝ) ≤ (b:ℝ)+1 := by exact_mod_cast hbM
    dsimp [δ]
    linarith
  have hs : 1 < A ∨ 0 < δ := by
    rcases hstrict with h | h
    · left
      have h' : (2:ℝ) < M := by exact_mod_cast h
      dsimp [A]
      linarith
    · right
      simp [δ,h]
  have hn' : (n:ℝ) = (b:ℝ)+M*((j:ℝ)-1) := by simp [n,Nat.cast_sub hjp]
  have hjM : j-1 ≤ M*(j-1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (j-1) (show 1 ≤ M by omega)
  have hjn : j ≤ n := by dsimp [n]; omega
  have hmean : referenceMean A = 1/(M:ℝ) := by unfold referenceMean A; ring_nf
  have H := shifted_mean_cdf_strict hA hδ zero_lt_one hjR hs
  rw [hmean] at H
  change binomialUpperTail n j (1/(M:ℝ)) < _
  rw [binomialUpperTail_eq_betaCDF hjp hjn,binomialUpperTail_eq_betaCDF Nat.zero_lt_one hb]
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

theorem binomial_envelope_endpoint_symm (j : ℕ) (hj : 0 < j) :
    binomialUpperTail (1+2*(j-1)) j (1/2:ℝ) = binomialUpperTail 1 1 (1/2:ℝ) := by
  rw [binomialUpperTailAll]
  simpa [show 2*(j-1)+1 = 1+2*(j-1) by omega,show j-1+1=j by omega] using oddBinomialHalf (j-1)

#print axioms binomial_envelope_endpoint_strict
#print axioms binomial_envelope_endpoint_symm
end
end BetaTails
