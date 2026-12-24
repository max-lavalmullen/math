import MathProofs.OrderValueCapParam

namespace OrderValue
noncomputable section

theorem uniform_cutoff_envelope {n : ℕ} (X : Law n) (t u l h : ℝ)
    (htu : t≤u) (hu : 0≤u) (hul : u≤l) (hlh : l≤h) :
    let mid := (l+h)/2
    let s := cutoffSlope X t u
    let E := mu X-cap X u
    tentMean X l h≤(h-l)*s ∧
    (mid-u)*tentMean X l h≤(h-l)*E ∧
    mid+max 0 (E-(mid-u)*s)≤stop X mid := by
  rcases eq_or_lt_of_le htu with H | H
  · subst t
    simpa only [cutoffSlope, lt_self_iff_false, if_false] using
      coincident_cutoff X u l h hu hul hlh
  · simpa only [cutoffSlope, if_pos H] using two_cutoff_envelope X t u l h H hu hul hlh

theorem tentMean_nonneg {n : ℕ} (X : Law n) (l h : ℝ) : 0 ≤ tentMean X l h := by
  rw [tentMean_eq]
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (X.pp i)
  unfold tent
  have A := le_max_left (X.x i) l
  have B := le_max_left (X.x i) h
  have C := le_max_right (X.x i) l
  have D := le_max_right (X.x i) h
  have Q : max (X.x i) ((l+h)/2) ≤ (max (X.x i) l+max (X.x i) h)/2 :=
    max_le (by linarith only [A,B]) (by linarith only [C,D])
  linarith only [Q]

#print axioms uniform_cutoff_envelope
end
end OrderValue
