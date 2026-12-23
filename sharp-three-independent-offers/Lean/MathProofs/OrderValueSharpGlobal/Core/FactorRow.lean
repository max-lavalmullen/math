import MathProofs.OrderValueSharpGlobal.Core.DualRow
namespace OrderValueBox
noncomputable section

/-- Pick one valid lower bound on the stopping payoff on the entire box.
The third branch is algebraically factored to reduce interval dependencies. -/
def factorRow (choice : Nat) (μ cap lvl loMean w z slope α K : ℝ) : ℝ :=
  let E := max 0 (μ-cap)
  let δ := max 0 (loMean-(w+z)*(1/2))
  let d := |w-z|
  if choice=0 then α*E+max 0 (d-α*δ)*slope-K*(lvl+δ)
  else if choice=1 then α*E+max 0 (d-α*δ)*slope-K*μ
  else (max 0 (d-α*δ)+K*δ)*slope+(α-K)*E-K*(lvl+δ)

theorem dualRow_le_factor (choice : Nat) (μ cap lvl loMean w z slope α K : ℝ)
    (hK : 0≤K) :
    dualRow μ cap lvl loMean w z slope α K ≤
      factorRow choice μ cap lvl loMean w z slope α K := by
  let E := max 0 (μ-cap)
  let δ := max 0 (loMean-(w+z)*(1/2))
  let d := |w-z|
  let Z := max (lvl+δ) (max μ (lvl+E+(1-slope)*δ))
  have b0 : lvl+δ ≤ Z := le_max_left _ _
  have b1 : μ ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
  have b2 : lvl+E+(1-slope)*δ ≤ Z := (le_max_right _ _).trans (le_max_right _ _)
  unfold factorRow
  change α*E+max 0 (d-α*δ)*slope-K*Z ≤ _
  split
  · have H := mul_le_mul_of_nonneg_left b0 hK
    linarith only [H]
  · split
    · have H := mul_le_mul_of_nonneg_left b1 hK
      linarith only [H]
    · have H := mul_le_mul_of_nonneg_left b2 hK
      change α*E+max 0 (d-α*δ)*slope-K*Z ≤
        (max 0 (d-α*δ)+K*δ)*slope+(α-K)*E-K*(lvl+δ)
      nlinarith only [H,show (max 0 (d-α*δ)+K*δ)*slope+(α-K)*E-K*(lvl+δ)=
        α*E+max 0 (d-α*δ)*slope-K*(lvl+E+(1-slope)*δ) by ring]

theorem factorRows_sound
    (c1 c2 c3 : Nat)
    {a b x y z p u v xs ys zs cb ca ba xr ky kz kp ku kv
       q1 q2 q3 r1 r2 r3 J1 J2 J3 H1 H2 H3 H R K α1 α2 α3 β1 β2 β3 : ℝ}
    (A : RowHyp a p 1 b u v xs cb xr kp q1 r1 J1 H1)
    (B : RowHyp b u 1 a p z ys ca ky ku q2 r2 J2 H2)
    (C : RowHyp 1 v b a x y zs ba kz kv q3 r3 J3 H3)
    (a1 : 0≤α1) (a2 : 0≤α2) (a3 : 0≤α3)
    (b1 : 0≤β1) (b2 : 0≤β2) (b3 : 0≤β3)
    (hK : 0≤K) (hH : H1+H2+H3=3*H) (hJ : 12*(R-H)≤J1+J2+J3) :
    12*(R-H)-K*(3*H) ≤
      factorRow c1 a p 1 b u v (dualCut xr cb xs kp β1) α1 K+
      factorRow c2 b u 1 a p z (dualCut ky ca ys ku β2) α2 K+
      factorRow c3 1 v b a x y (dualCut kz ba zs kv β3) α3 K := by
  have P := dualRows_sound A B C a1 a2 a3 b1 b2 b3 hK hH hJ
  exact P.trans (add_le_add (add_le_add
    (dualRow_le_factor c1 a p 1 b u v (dualCut xr cb xs kp β1) α1 K hK)
    (dualRow_le_factor c2 b u 1 a p z (dualCut ky ca ys ku β2) α2 K hK))
    (dualRow_le_factor c3 1 v b a x y (dualCut kz ba zs kv β3) α3 K hK))

#print axioms dualRow_le_factor
#print axioms factorRows_sound
end
end OrderValueBox
