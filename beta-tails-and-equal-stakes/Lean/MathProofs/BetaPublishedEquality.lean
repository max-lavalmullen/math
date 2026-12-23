import MathProofs.BetaBinomialStrictTransfer
import MathProofs.BetaEnvelopeStrictEndpoint

/-! Equality classification for positive, noncertain trials and j ≥ 2. -/
namespace BetaTails
noncomputable section

theorem reciprocal_envelope_interior_strict {M b j : ℕ} {p : ℝ}
    (hM : 2 ≤ M) (hb : 0 < b) (hj : 1 < j) (hMb : b ≤ M) (hbM : M ≤ b+1)
    (hp : 0 < p) (hpb : p < 1/(M:ℝ)) :
    binomialUpperTail (b+M*(j-1)) j p < binomialUpperTail b 1 p := by
  let n := b+M*(j-1)
  have hjp : 0 < j := by omega
  have hM' : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hn' : (n:ℝ) = (b:ℝ)+M*((j:ℝ)-1) := by simp [n,Nat.cast_sub hjp]
  have hjM : j-1 ≤ M*(j-1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (j-1) (show 1 ≤ M by omega)
  have hjn : j ≤ n := by dsimp [n]; omega
  have hnb : b-1 ≤ n-j := by dsimp [n]; omega
  have hP : 1/(M:ℝ) ≤ 1 := (div_le_one (by linarith : (0:ℝ)<M)).2 (by linarith)
  have hen : ((n:ℝ)-b)*(1/(M:ℝ)) = (j:ℝ)-1 := by
    rw [hn']
    field_simp [show (M:ℝ) ≠ 0 by linarith]
  exact binomial_envelope_transfer_strict hj hb hnb hjn hp hpb hP hen
    (integral_reciprocal_envelope hM hb hjp hMb hbM (by positivity) le_rfl)

theorem published_equal_stakes_equality_interior {t p : ℝ} {j N : ℕ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hp : 0 < p) (hp₁ : p < 1)
    (hj : 1 < j) (hN : 0 < N) (hpN : p ≤ 1/(N:ℝ)) (htN : 1/(N:ℝ) ≤ t) :
    binomialUpperTail ⌊(j:ℝ)/t⌋₊ j p = 1-(1-p)^⌊(1:ℝ)/t⌋₊ ↔
      ⌊(1:ℝ)/t⌋₊ = 1 ∧ p = 1/2 ∧ ⌊(j:ℝ)/t⌋₊ = 2*j-1 := by
  let b : ℕ := ⌊(1:ℝ)/t⌋₊
  let m : ℕ := ⌊(j:ℝ)/t⌋₊
  change binomialUpperTail m j p = 1-(1-p)^b ↔ b=1 ∧ p=1/2 ∧ m=2*j-1
  have hjp : 0 < j := by omega
  have hb : 0 < b := by
    have H : (1:ℝ) ≤ 1/t := (le_div_iff₀ ht).2 (by simpa using ht₁)
    exact (Nat.le_floor_iff (by positivity)).2 (by simpa using H)
  have hjm : j ≤ m := by
    apply (Nat.le_floor_iff (by positivity)).2
    exact (le_div_iff₀ ht).2 (by nlinarith [show (0:ℝ) ≤ j by positivity])
  rw [← binomialUpperTail_one_success hb]
  constructor
  · intro hEq
    by_cases hT : t=1
    · subst t
      have H : binomialUpperTail m j p < binomialUpperTail b 1 p := by
        simpa [m,b,binomialUpperTailAll] using pow_lt_self_of_lt_one₀ hp hp₁ hj
      exact False.elim (H.ne hEq)
    rcases equalStakesEnvelope t p j N ht hN hjp hpN htN with ⟨hBN,htE,hm⟩ | ⟨hBN,hm,hpE⟩
    · change b = N at hBN
      change m = N*j at hm
      have hNN : 2 ≤ N := by
        by_contra! h
        have he : N = 1 := by omega
        exact hT (by simpa [he] using htE)
      have he : m = b+N*(j-1) := by
        rw [hm,hBN]
        have hje : j = j-1+1 := by omega
        conv_lhs => rw [hje,mul_add,mul_one]
        omega
      rw [he] at hEq
      rcases hpN.lt_or_eq with h | h
      · exact False.elim ((reciprocal_envelope_interior_strict hNN hb hj hBN.le (by omega) hp h).ne hEq)
      · rw [h] at hEq
        exact False.elim ((binomial_envelope_endpoint_strict hNN hb hj (by omega)
          (Or.inr hBN)).ne hEq)
    · change m < (b+1)*j at hm
      change p ≤ 1/((b+1:ℕ):ℝ) at hpE
      let M := b+1
      let n := b+M*(j-1)
      have hMM : 2 ≤ M := by dsimp [M]; omega
      have hm' : m ≤ n := by
        have hje : j = j-1+1 := by omega
        conv at hm => rhs; rw [hje,mul_add,mul_one]
        dsimp [n,M]
        omega
      have hweak := binomialUpperTail_trial_mono hjp hjm hm' hp.le hp₁.le
      rcases hpE.lt_or_eq with h | h
      · have H := reciprocal_envelope_interior_strict hMM hb hj (show b ≤ M by omega) le_rfl hp h
        exact False.elim ((hweak.trans_lt H).ne hEq)
      · have hEqM : p = 1/(M:ℝ) := h
        by_cases hB : b=1
        · have hMe : M=2 := by dsimp [M]; omega
          have hpe : p=1/2 := by rw [hEqM,hMe,Nat.cast_ofNat]
          have hmEq : m=n := by
            by_contra! hne
            have hsucc : m+1 ≤ n := by omega
            have H := (binomialUpperTail_trial_succ_strict hjp hjm hp hp₁).trans_le
              (binomialUpperTail_trial_mono hjp (by omega) hsucc hp.le hp₁.le)
            have hE : binomialUpperTail n j p ≤ binomialUpperTail b 1 p :=
              integral_reciprocal_envelope hMM hb hjp (by omega) le_rfl hp.le hpE
            exact (H.trans_le hE).ne hEq
          refine ⟨hB,hpe,?_⟩
          rw [hmEq,show n=1+2*(j-1) by simp [n,hB,hMe]]
          omega
        · have hMG : 2 < M := by dsimp [M]; omega
          have H := binomial_envelope_endpoint_strict hMM hb hj (show M≤b+1 from le_rfl) (Or.inl hMG)
          rw [← hEqM] at H
          exact False.elim ((hweak.trans_lt H).ne hEq)
  · rintro ⟨heB,heP,heM⟩
    rw [heB,heP,heM,show 2*j-1 = 1+2*(j-1) by omega]
    exact binomial_envelope_endpoint_symm j hjp

#print axioms published_equal_stakes_equality_interior
end
end BetaTails
