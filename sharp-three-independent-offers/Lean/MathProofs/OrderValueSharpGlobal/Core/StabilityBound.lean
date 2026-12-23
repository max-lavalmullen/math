import MathProofs.OrderValueSharpGlobal.Core.PackedStability
import MathProofs.OrderValueSharpGlobal.Core.ShiftedCosts

namespace SharpIntervals
open OrderValue
noncomputable section

def optimalA : ℝ := (8-exactK)/(16-9*exactK)

def stabilityScore {n m l : ℕ} (X : Law n) (Y : Law m) (Z : Law l) : ℝ :=
  let a := mu X
  let b := mu Y
  cap X 1+(cap X b-b*cap X 1)+(a-cap Y a)+(a-cap Z a)+
    (b-cap Z b-(b/a)*(a-cap Z a))+(a-optimalA)^2

def stabilityConclusion {n m l : ℕ} (X : Law n) (Y : Law m) (Z : Law l) : Prop :=
  12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z) ≤ -((1:ℝ)/2^40)*stabilityScore X Y Z

theorem stabilityScore_le_six {n m l : ℕ} (X : Law n) (Y : Law m) (Z : Law l)
    (hab : mu X ≤ mu Y) (hb : mu Y ≤ 1) : stabilityScore X Y Z ≤ 6 := by
  let a := mu X
  let b := mu Y
  have a0 : 0 ≤ a := mu_nonneg X
  have b0 : 0 ≤ b := mu_nonneg Y
  have a1 : a ≤ 1 := hab.trans hb
  have hpa := cap_bounds X 1 zero_le_one
  have hxb := cap_bounds X b b0
  have hya := cap_bounds Y a a0
  have hza := cap_bounds Z a a0
  have hvb := cap_bounds Z b b0
  have wo : 0 ≤ b*cap X 1 := mul_nonneg b0 hpa.1
  have vz : 0 ≤ (b/a)*(a-cap Z a) :=
    mul_nonneg (div_nonneg b0 a0) (sub_nonneg.mpr hza.2.2)
  have o : (542998588:ℝ)/1000000000 ≤ optimalA ∧ optimalA ≤ (542998590:ℝ)/1000000000 :=
    candidate_opt_interval
  have A : -1 ≤ a-optimalA := by linarith only [o.2,a0]
  have B : a-optimalA ≤ 1 := by linarith only [o.1,a1]
  have C : (a-optimalA)^2 ≤ 1 := by
    have E := mul_nonneg (show 0 ≤ 1+(a-optimalA) by linarith only [A])
      (show 0 ≤ 1-(a-optimalA) by linarith only [B])
    nlinarith only [E]
  unfold stabilityScore
  dsimp only
  linarith only [a1,hb,hpa.2.2,hxb.2.2,hya.1,hza.1,hvb.1,wo,vz,C]

private theorem hidden_ge_last_mean {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    mu Z ≤ H3 X Y Z := by
  have b (U : Law m) : mu Z ≤ averageAfter U Z := by
    unfold averageAfter after
    linarith only [stop_ge_level U (mu Z), stop_ge_mu Z (mu U)]
  have c : mu Z ≤ averageAfter Z X := by
    unfold averageAfter after
    linarith only [stop_ge_level X (mu Z), stop_ge_mu Z (mu X)]
  unfold H3
  linarith only [(b Y).trans (stop_ge_level X _),
    c.trans (stop_ge_level Y _), stop_ge_mu Z (averageAfter X Y)]

theorem stability_of_numeric {n m l : ℕ} (X : Law n) (Y : Law m) (Z : Law l)
    (hab : mu X ≤ mu Y) (hb : mu Y ≤ mu Z) (hz : mu Z = 1)
    (hn : 12*(R3 X Y Z-H3 X Y Z)-((1769950275:ℝ)/10000000000)*(3*H3 X Y Z) ≤ 0) :
    stabilityConclusion X Y Z := by
  have hH : 1 ≤ 3*H3 X Y Z := by
    have P := hidden_ge_last_mean X Y Z
    linarith only [P,hz]
  unfold stabilityConclusion
  change 12*(R3 X Y Z-H3 X Y Z)-targetK*(3*H3 X Y Z) ≤ _
  have hn' : 12*(R3 X Y Z-H3 X Y Z)-3*((1769950275:ℝ)/10^10)*H3 X Y Z ≤ 0 := by
    norm_num at hn ⊢
    linarith only [hn]
  have g := numeric_six_penalties hH (stabilityScore_le_six X Y Z hab (hb.trans_eq hz)) hn'
  linarith only [g, show targetK*(3*H3 X Y Z) = 3*targetK*H3 X Y Z by ring]

theorem stability_of_analytic {n m l : ℕ} {C : CapsRegion} {r : Raw}
    {X : Law n} {Y : Law m} {Z : Law l}
    (hC : Contains C r) (hu : RawUnit r) (hm : Represents r X Y Z)
    (hs : stabilityLeaf C = true) : stabilityConclusion X Y Z := by
  have g := stabilityLeaf_law hC hu hm hs
  have sq := mul_nonneg (show (0:ℝ) ≤ 1/2^22-1/2^40 by norm_num)
    (sq_nonneg (r.a-optimalA))
  unfold stabilityConclusion stabilityScore
  dsimp only
  rw [hm.hX,hm.hY]
  change 12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z) ≤
    -((1:ℝ)/2^40)*(cap X 1+(cap X r.b-r.b*cap X 1)+(r.a-cap Y r.a)+(r.a-cap Z r.a)+
      (r.b-cap Z r.b-(r.b/r.a)*(r.a-cap Z r.a))+(r.a-optimalA)^2)
  unfold optimalA at sq ⊢
  linarith only [g,sq]

#print axioms stabilityScore_le_six
#print axioms stability_of_numeric
#print axioms stability_of_analytic
end
end SharpIntervals
