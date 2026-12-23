import MathProofs.OrderValueSharpGlobal.Core.BlendEquality
import MathProofs.OrderValueSharpGlobal.Core.BlendTelescope
import MathProofs.OrderValueSharpGlobal.Core.SquareCheck
namespace SharpIntervals
open OrderValue

noncomputable def exactK : ℝ := (200-16*Real.sqrt 102)/217
def exactKBox : B :=
  ⟨(1769950275*Q)/10000000000,
    OrderValueDyadic.up (1769950277*Q) 10000000000⟩
def optBox : B :=
  ⟨(542998588*Q)/1000000000,
    OrderValueDyadic.up (542998590*Q) 1000000000⟩
theorem exactK_inside : Inside exactKBox exactK := by
  exact ⟨(contains_rat 1769950275 10000000000 (by decide)).1.trans candidate_k_interval.1,
    candidate_k_interval.2.trans (contains_rat 1769950277 10000000000 (by decide)).2⟩
theorem opt_inside : Inside optBox ((8-exactK)/(16-9*exactK)) := by
  exact ⟨(contains_rat 542998588 1000000000 (by decide)).1.trans candidate_opt_interval.1,
    candidate_opt_interval.2.trans (contains_rat 542998590 1000000000 (by decide)).2⟩

def analyticPacket (A Bp P W Y Z D : B) : Bool :=
  stepGuards A Bp exactKBox P W Y Z D &&
  squareGood (sub A optBox) (stepCosts A Bp exactKBox P W Y Z D)

theorem analyticPacket_sound {A Bp P W Y Z D : B} {a b p w y z d : ℝ}
    (ha : Inside A a) (hb : Inside Bp b)
    (hp : Inside P p) (hw : Inside W w) (hy : Inside Y y)
    (hz : Inside Z z) (hd : Inside D d)
    (a0 : 0 < a) (iab : a < b) (b1 : b < 1) (t3 : 0 < a+y-(b*p+w))
    (ok : analyticPacket A Bp P W Y Z D = true) :
    replayExpr a b exactK p w y z d ≤ 0 := by
  simp only [analyticPacket,Bool.and_eq_true] at ok
  have H := telescoped_upper ha hb exactK_inside hp hw hy hz hd ok.1
  have I := candidate_margin_plus_cost a0.le (by linarith)
    (sub_sound ha opt_inside) H ok.2
  have k0 : 0 ≤ exactK :=
    (by norm_num : (0 : ℝ) ≤ 1769950275/10000000000).trans candidate_k_interval.1
  have hT : ((a+y)+-((b*p)+w)) * (2 : ℝ)⁻¹ ≠ 0 := by
    apply ne_of_gt
    rw [← sub_eq_add_neg]
    exact mul_pos t3 (by norm_num)
  have f := simplified_eq_replay (k:=exactK) (z:=z) (d:=d) a0.ne' (by linarith) (by linarith) hT
  rw [blendExact_eq_simplified, f] at I
  have r₀ : blendExact a b exactK 0 0 0 0 0 = replayExpr a b exactK 0 0 0 0 0 := by
    rw [blendExact_eq_simplified]
    apply simplified_eq_replay a0.ne' (by linarith) (by linarith)
    norm_num
    linarith
  rw [r₀,replayExpr_zero_alt a0 iab b1 k0] at I
  dsimp only [exactK] at I ⊢
  linarith only [I]

#print axioms analyticPacket_sound
end SharpIntervals
