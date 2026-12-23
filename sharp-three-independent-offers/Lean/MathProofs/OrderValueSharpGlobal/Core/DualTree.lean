import MathProofs.OrderValueSharpGlobal.Core.DualPolicy
import MathProofs.OrderValueDyadicCertificate
namespace SharpIntervals
open OrderValue OrderValueDyadic

def sharpen (b : B) : B := ⟨256*b.lo,256*b.hi⟩
theorem sharpen_val (x : ℤ) : val (256*x) = (scaled x : ℝ) := by
  simp [val,scaled,Q,S,Int.cast_mul,Rat.cast_div]
  ring
theorem sharpen_sound {b : B} {x : ℝ} (h : DH b x) : Inside (sharpen b) x := by
  unfold Inside sharpen
  simp only [sharpen_val]
  exact h

def capsOf (R : Region) : CapsRegion := ⟨R 0,R 1,R 2,R 3,R 4,R 5,R 6,R 7⟩
def capsSharp (R : Region) : CapsRegion := capsOf (fun i => sharpen (R i))
noncomputable def rawPoint (r : Raw) : Fin 8 → ℝ :=
  ![r.b,r.ka,r.kx,r.ky,r.kz,r.kp,r.ku,r.kv]

def DualCoverBox (R : Region) : Prop := ∀ r : Raw, In R (rawPoint r) → DualCovered r

inductive DualCert
  | old
  | stronger
  | analytic
  | dual
  | split (i : Fin 8) (l r : DualCert)

def dualChecks (R : Region) : DualCert → Bool
  | .old => decide (0 ≤ tightMargin 10000000000 1769950275 (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) (R 6) (R 7))
  | .stronger => strongLeaf (capsSharp R)
  | .analytic => analyticLeaf (capsSharp R)
  | .dual => dualLeaf (capsSharp R)
  | .split i l r => dualChecks (cutBox R i).1 l && dualChecks (cutBox R i).2 r

theorem cover_join {R : Region} {i : Fin 8}
    (L : DualCoverBox (cutBox R i).1) (H : DualCoverBox (cutBox R i).2) : DualCoverBox R := by
  intro r hr
  rcases half_cover hr i with left | right
  · exact L r left
  · exact H r right

theorem capsSharp_contains {r : Raw} {R : Region} (hr : In R (rawPoint r)) :
    Contains (capsSharp R) r :=
  ⟨sharpen_sound (hr 0),sharpen_sound (hr 1),sharpen_sound (hr 2),sharpen_sound (hr 3),
   sharpen_sound (hr 4),sharpen_sound (hr 5),sharpen_sound (hr 6),sharpen_sound (hr 7)⟩

theorem dualChecks_cover {R : Region} {t : DualCert} (ok : dualChecks R t = true) :
    DualCoverBox R := by
  induction t generalizing R with
  | old =>
    intro r hr
    exact ⟨capsOf R,Or.inl ⟨hr 0,hr 1,hr 2,hr 3,hr 4,hr 5,hr 6,hr 7,of_decide_eq_true ok⟩⟩
  | stronger =>
    intro r hr
    exact ⟨capsSharp R,Or.inr ⟨capsSharp_contains hr,Or.inl ok⟩⟩
  | analytic =>
    intro r hr
    exact ⟨capsSharp R,Or.inr ⟨capsSharp_contains hr,Or.inr (Or.inl ok)⟩⟩
  | dual =>
    intro r hr
    exact ⟨capsSharp R,Or.inr ⟨capsSharp_contains hr,Or.inr (Or.inr ok)⟩⟩
  | split i l r hl hr =>
    simp only [dualChecks,Bool.and_eq_true] at ok
    exact cover_join (i:=i) (hl ok.1) (hr ok.2)

theorem cover_to_unit (h : DualCoverBox unit) : ∀ r : Raw, RawUnit r → DualCovered r := by
  intro r hu
  apply h r
  intro i
  have hOne : (scaled S : ℝ) = 1 := by norm_num [scaled,S]
  have U (x : ℝ) (hx : x ∈ Set.Icc 0 1) : DH ⟨0,S⟩ x := by
    simpa only [DH,OrderValueBox.Holds,realBox,scaled_zero,Rat.cast_zero,hOne] using hx
  fin_cases i
  · exact U _ hu.b
  · exact U _ hu.ka
  · exact U _ hu.kx
  · exact U _ hu.ky
  · exact U _ hu.kz
  · exact U _ hu.kp
  · exact U _ hu.ku
  · exact U _ hu.kv

#print axioms dualChecks_cover
#print axioms cover_to_unit
end SharpIntervals
