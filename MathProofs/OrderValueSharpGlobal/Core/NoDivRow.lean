import MathProofs.OrderValueBoxCombined
namespace OrderValueBox
noncomputable section

/-- A row envelope without dividing by the separation of the two means or
the expected continuation deficit. The cutoff slope is bounded directly
by the smaller-cap ratio, including when a gap is zero. -/
def noDivRow (μ cap lvl loMean w z slope K : ℝ) : ℝ :=
  let E := max 0 (μ-cap)
  let δ := max 0 (loMean-(w+z)*(1/2))
  |w-z| *slope-K*max (lvl+δ) (max μ (lvl+E+(1-slope)*δ))

theorem noDivRow_sound
    {μ cap lvl loMean w z space gap rat k q r J H K : ℝ}
    (A : RowHyp μ cap lvl loMean w z space gap rat k q r J H)
    (hK : 0 ≤ K) :
    J-K*H ≤ noDivRow μ cap lvl loMean w z (k*rat) K := by
  let E := max 0 (μ-cap)
  let δ := max 0 (loMean-(w+z)*(1/2))
  have hs : k*q≤k*rat := mul_le_mul_of_nonneg_left A.qr A.k0
  have hr := A.rs.trans hs
  have hj : J≤|w-z| *(k*rat) := by
    rw [A.tent]
    exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  have d0 : 0≤δ := le_max_left _ _
  have H0 : lvl+δ ≤ H := by
    have B := A.stop
    have C : 0≤max 0 (E-δ*(k*q)) := le_max_left _ _
    change lvl+δ+max 0 (E-δ*(k*q))≤H at B
    linarith only [B,C]
  have H1 : lvl+E+(1-k*rat)*δ≤H := by
    have B := A.stop
    change lvl+δ+max 0 (E-δ*(k*q))≤H at B
    have C := le_max_right (0:ℝ) (E-δ*(k*q))
    have D := mul_le_mul_of_nonneg_left hs d0
    linarith only [B,C,D,
      show (1-k*rat)*δ=δ-δ*(k*rat) by ring]
  have H2 : max (lvl+δ) (max μ (lvl+E+(1-k*rat)*δ))≤H :=
    max_le H0 (max_le A.mean H1)
  have hKH := mul_le_mul_of_nonneg_left H2 hK
  unfold noDivRow
  change _ ≤ |w-z| *(k*rat)-K*max (lvl+δ) (max μ (lvl+E+(1-k*rat)*δ))
  linarith only [hj,hKH]

theorem noDivRows_sound
    {a b x y z p u v xs ys zs cb ca ba xr ky kz kp ku kv
       q1 q2 q3 r1 r2 r3 J1 J2 J3 H1 H2 H3 H R K : ℝ}
    (A : RowHyp a p 1 b u v xs cb xr kp q1 r1 J1 H1)
    (B : RowHyp b u 1 a p z ys ca ky ku q2 r2 J2 H2)
    (C : RowHyp 1 v b a x y zs ba kz kv q3 r3 J3 H3)
    (hK : 0≤K) (hH : H1+H2+H3=3*H) (hJ : 12*(R-H)≤J1+J2+J3) :
    12*(R-H)-K*(3*H) ≤
      noDivRow a p 1 b u v (kp*xr) K+
      noDivRow b u 1 a p z (ku*ky) K+
      noDivRow 1 v b a x y (kv*kz) K := by
  have L := noDivRow_sound A hK
  have M := noDivRow_sound B hK
  have N := noDivRow_sound C hK
  rw [←hH]
  linarith only [L,M,N,hJ,show K*(H1+H2+H3)=K*H1+K*H2+K*H3 by ring]

#print axioms noDivRow_sound
#print axioms noDivRows_sound
end
end OrderValueBox
