import MathProofs.EqualMeansFrontier.EqualMeansNearOptimal
namespace OrderValue
noncomputable section

def equalEscapeMass : ℝ := equalFrontierC-equalFrontierC/(2+equalFrontierC)

/-- This scalar function is one-Lipschitz on the nonnegative half-line. -/
theorem equal_shoulder_gap_lipschitz {c d : ℝ} (hc : 0≤c) (hd : 0≤d) :
    |(c-c/(2+c))-(d-d/(2+d))| ≤ |c-d| := by
  have C : 0<2+c := by linarith
  have D : 0<2+d := by linarith
  have P := mul_pos C D
  have H : 2≤(2+c)*(2+d) := by nlinarith only [hc,hd,mul_nonneg hc hd]
  have z0 : 0≤1-2/((2+c)*(2+d)) := sub_nonneg.mpr ((div_le_iff₀ P).2 (by simpa using H))
  have z1 : 1-2/((2+c)*(2+d))≤1 := sub_le_self _ (div_nonneg (by norm_num) P.le)
  rw [show (c-c/(2+c))-(d-d/(2+d))=(c-d)*(1-2/((2+c)*(2+d))) by
    field_simp [C.ne',D.ne'] <;> ring,abs_mul,abs_of_nonneg z0]
  exact mul_le_of_le_one_right (abs_nonneg _) z1

theorem equalEscapeMass_pos : 0<equalEscapeMass := by
  have pc : 0<equalFrontierC := by linarith [equalFrontier_c_range.1]
  unfold equalEscapeMass
  apply sub_pos.mpr
  apply (div_lt_iff₀ (by linarith : 0<2+equalFrontierC)).2
  nlinarith only [pc,sq_nonneg equalFrontierC]

/-- At every fixed cutoff, the high-stop offer retains asymptotically at least
the explicit limiting escaped mean. This statement is a deterministic modulus. -/
theorem equal_tail_escape_modulus {n : ℕ} (Z : Law n) {b c ε R : ℝ}
    (c0 : 0≤c) (eps0 : 0≤ε) (R0 : 0≤R)
    (bclose : |b-c/(2+c)|≤ε)
    (cclose : 3*(c-equalFrontierC)^2≤ε)
    (tail : c-b-R*ε/2≤tailMeanAbove Z R) :
    equalEscapeMass-Real.sqrt (ε/3)-ε-R*ε/2≤tailMeanAbove Z R := by
  have pc := (by linarith [equalFrontier_c_range.1] : 0≤equalFrontierC)
  have hc : |c-equalFrontierC|≤Real.sqrt (ε/3) := by
    have H := Real.sq_sqrt (show 0≤ε/3 by positivity)
    have h := Real.sqrt_nonneg (ε/3)
    by_contra! bad
    have Q := sq_lt_sq' (show -|c-equalFrontierC|<Real.sqrt (ε/3) by linarith [abs_nonneg (c-equalFrontierC)]) bad
    rw [sq_abs] at Q
    linarith
  have L := (equal_shoulder_gap_lipschitz c0 pc).trans hc
  have LL := (abs_le.mp L).1
  have BC := (abs_le.mp bclose).2
  unfold equalEscapeMass
  linarith only [LL,BC,tail]

#print axioms equal_shoulder_gap_lipschitz
#print axioms equalEscapeMass_pos
#print axioms equal_tail_escape_modulus
end
end OrderValue
