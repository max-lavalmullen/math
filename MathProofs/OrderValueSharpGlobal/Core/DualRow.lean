import MathProofs.OrderValueSharpGlobal.Core.NoDivRow
namespace OrderValueBox
noncomputable section

def dualCut (rat gap space k β : ℝ) : ℝ :=
  k*(β*space+max 0 (1-β*gap)*rat)

def dualRow (μ cap lvl loMean w z slope α K : ℝ) : ℝ :=
  let E := max 0 (μ-cap)
  let δ := max 0 (loMean-(w+z)*(1/2))
  α*E+max 0 (|w-z|-α*δ)*slope-K*max (lvl+δ) (max μ (lvl+E+(1-slope)*δ))

theorem dualCut_upper {μ cap lvl loMean w z space gap rat k q r J H β : ℝ}
    (A : RowHyp μ cap lvl loMean w z space gap rat k q r J H)
    (hβ : 0≤β) : k*q ≤ dualCut rat gap space k β := by
  have B := mul_le_mul_of_nonneg_left A.qg hβ
  have C := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (1-β*gap)) A.q0
  have D := mul_le_mul_of_nonneg_left A.qr (le_max_left (0:ℝ) (1-β*gap))
  have E : q ≤ β*space+max 0 (1-β*gap)*rat := by
    nlinarith only [B,C,D,show β*(gap*q)+(1-β*gap)*q=q by ring]
  exact mul_le_mul_of_nonneg_left E A.k0

theorem dualRow_sound {μ cap lvl loMean w z space gap rat k q r J H α β K : ℝ}
    (A : RowHyp μ cap lvl loMean w z space gap rat k q r J H)
    (hα : 0≤α) (hβ : 0≤β) (hK : 0≤K) :
    J-K*H ≤ dualRow μ cap lvl loMean w z (dualCut rat gap space k β) α K := by
  let E := max 0 (μ-cap)
  let δ := max 0 (loMean-(w+z)*(1/2))
  let s := dualCut rat gap space k β
  have hs : k*q≤s := dualCut_upper A hβ
  have hr := A.rs.trans hs
  have hlim := mul_le_mul_of_nonneg_left A.limit hα
  have hd := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (|w-z|-α*δ)) A.r0
  have hx := mul_le_mul_of_nonneg_left hr (le_max_left (0:ℝ) (|w-z|-α*δ))
  have hj : J≤α*E+max 0 (|w-z|-α*δ)*s := by
    rw [A.tent]
    change α*(δ*r)≤α*E at hlim
    nlinarith only [hlim,hd,hx,show α*(δ*r)+(|w-z|-α*δ)*r=|w-z| *r by ring]
  have d0 : 0≤δ := le_max_left _ _
  have H0 : lvl+δ ≤ H := by
    have B := A.stop
    have C : 0≤max 0 (E-δ*(k*q)) := le_max_left _ _
    change lvl+δ+max 0 (E-δ*(k*q))≤H at B
    linarith only [B,C]
  have H1 : lvl+E+(1-s)*δ≤H := by
    have B := A.stop
    change lvl+δ+max 0 (E-δ*(k*q))≤H at B
    have C := le_max_right (0:ℝ) (E-δ*(k*q))
    have D := mul_le_mul_of_nonneg_left hs d0
    linarith only [B,C,D,show (1-s)*δ=δ-δ*s by ring]
  have H2 : max (lvl+δ) (max μ (lvl+E+(1-s)*δ))≤H :=
    max_le H0 (max_le A.mean H1)
  have hKH := mul_le_mul_of_nonneg_left H2 hK
  unfold dualRow
  change _ ≤ α*E+max 0 (|w-z|-α*δ)*s-K*max (lvl+δ) (max μ (lvl+E+(1-s)*δ))
  linarith only [hj,hKH]

theorem dualRows_sound
    {a b x y z p u v xs ys zs cb ca ba xr ky kz kp ku kv
       q1 q2 q3 r1 r2 r3 J1 J2 J3 H1 H2 H3 H R K α1 α2 α3 β1 β2 β3 : ℝ}
    (A : RowHyp a p 1 b u v xs cb xr kp q1 r1 J1 H1)
    (B : RowHyp b u 1 a p z ys ca ky ku q2 r2 J2 H2)
    (C : RowHyp 1 v b a x y zs ba kz kv q3 r3 J3 H3)
    (a1 : 0≤α1) (a2 : 0≤α2) (a3 : 0≤α3)
    (b1 : 0≤β1) (b2 : 0≤β2) (b3 : 0≤β3)
    (hK : 0≤K) (hH : H1+H2+H3=3*H) (hJ : 12*(R-H)≤J1+J2+J3) :
    12*(R-H)-K*(3*H) ≤
      dualRow a p 1 b u v (dualCut xr cb xs kp β1) α1 K+
      dualRow b u 1 a p z (dualCut ky ca ys ku β2) α2 K+
      dualRow 1 v b a x y (dualCut kz ba zs kv β3) α3 K := by
  have L := dualRow_sound A a1 b1 hK
  have M := dualRow_sound B a2 b2 hK
  have N := dualRow_sound C a3 b3 hK
  rw [←hH]
  linarith only [L,M,N,hJ,show K*(H1+H2+H3)=K*H1+K*H2+K*H3 by ring]

#print axioms dualCut_upper
#print axioms dualRow_sound
#print axioms dualRows_sound
end
end OrderValueBox
