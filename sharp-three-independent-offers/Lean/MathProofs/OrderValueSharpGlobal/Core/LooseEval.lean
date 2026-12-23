import MathProofs.OrderValueSharpGlobal.Core.SharpSlopes
import MathProofs.OrderValueSharpGlobal.Core.LooseOpt
import MathProofs.OrderValueSharpGlobal.Core.StrongEval
namespace SharpIntervals
open OrderValue

theorem inside_nonneg {a : B} {x : ℝ} (hx : Inside a x) (h : 0 ≤ a.lo) : 0 ≤ x :=
  by simpa only [val_0] using (val_mon h).trans hx.1

theorem inside_nonpos {a : B} {x : ℝ} (hx : Inside a x) (h : a.hi ≤ 0) : x ≤ 0 :=
  hx.2.trans (by simpa only [val_0] using val_mon h)

def looseInterval (d E V Dom q t s a S2 : B) : B :=
  let e := sub a s
  let den := add q t
  let J2 := inf (mul d S2) (mul d (div E t))
  let base := sub J2 (mul e E)
  let D := sub d (mul e t)
  let L := if 0 ≤ e.lo ∧ 0 ≤ D.lo then inf base (div (mul D Dom) den) else base
  sub L (mul e V)

theorem looseInterval_upper {D EE VV Dom QQ T SS AA S2 : B}
    {d E V Bq q t s a S₂ J : ℝ}
    (hd : Inside D d) (he : Inside EE E) (hv : Inside VV V) (hB : Inside Dom Bq)
    (hq : Inside QQ q) (ht : Inside T t) (hs : Inside SS s) (ha : Inside AA a)
    (hS2 : Inside S2 S₂)
    (tpos : 0 < T.lo) (qpos' : 0 < QQ.lo) (denpos : 0 < (add QQ T).lo)
    (e0 : 0 ≤ E) (v0 : 0 ≤ V) (s0 : 0 ≤ s) (cap : S₂ = (Bq-E)/q)
    (j₁ : J ≤ d*S₂) (j₂ : J ≤ d*(E/t)) :
    J+s*|E-V|-a*(E+V) ≤ val (looseInterval D EE VV Dom QQ T SS AA S2).hi := by
  let e := a-s
  let L := min (d*S₂) (d*(E/t))-e*E
  have encE := sub_sound ha hs
  have encD := sub_sound hd (mul_sound encE ht)
  have encL := sub_sound (inf_sound (mul_sound hd hS2) (mul_sound hd (div_sound he ht tpos))) (mul_sound encE he)
  have abs_le' : |E-V| ≤ E+V := abs_le.mpr ⟨by linarith,by linarith⟩
  have A := mul_le_mul_of_nonneg_left abs_le' s0
  have B := sub_le_sub_right (le_min j₁ j₂) (e*E)
  have bound {r : ℝ} (H : J-e*E ≤ r) : J+s*|E-V|-a*(E+V) ≤ r-e*V := by
    dsimp only [e] at H ⊢
    linarith only [H,A]
  have EP := mul_sound encE hv
  unfold looseInterval
  dsimp only
  split
  · rename_i good
    have s0' : 0 ≤ e := inside_nonneg encE good.1
    have s1' : e*t ≤ d := sub_nonneg.mp (inside_nonneg encD good.2)
    have Jp := two_line_deficit_balance (inside_positive ht tpos) (inside_positive hq qpos') s0' s1'
      (by rwa [← cap]) j₂
    have H := le_min B Jp
    have box := sub_sound (inf_sound encL (div_sound (mul_sound encD hB) (add_sound hq ht) denpos)) EP
    exact (bound H).trans box.2
  · exact (bound B).trans (sub_sound encL EP).2

#print axioms looseInterval_upper
end SharpIntervals
