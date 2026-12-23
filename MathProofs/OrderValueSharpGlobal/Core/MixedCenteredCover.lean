import MathProofs.OrderValueSharpGlobal.Core.FastStability
import MathProofs.OrderValueSharpGlobal.Core.FastOpsExpr
import MathProofs.OrderValueSharpGlobal.Core.CenteredRational

namespace SharpIntervals
open OrderValue OrderValueDyadic
noncomputable section

def sixOf (C : CapsRegion) : SixBox := ⟨C.b,C.ka,C.kx,C.ky,C.kz,C.kp⟩

theorem centerCheck_rational_law {C : CapsRegion} {r : Raw} {n m l : ℕ}
    {X : Law n} {Y : Law m} {Z : Law l}
    (T : Contains C r) (U : RawUnit r) (M : Represents r X Y Z)
    (ok : centerCheck (sixOf C) = true) :
    12*(R3 X Y Z-H3 X Y Z)-((1769950275:ℝ)/10000000000)*(3*H3 X Y Z)≤0 := by
  apply centerCheck_rational_bare X Y Z (C:=sixOf C) (b:=r.b) (ka:=r.ka) (kx:=r.kx) (ky:=r.ky) (kz:=r.kz) (kp:=r.kp)
    T.b T.ka T.kx T.ky T.kz T.kp (model_a_nonneg U) M.hX M.hY M.hZ M.hx M.hy M.hz _ ok
  rw [M.hp]
  unfold Raw.p Raw.dp Raw.cb Raw.x Raw.a
  rw [mul_comm r.kp]

def MixedCovered (r : Raw) : Prop := StabilityCovered r ∨
    ∃ C : CapsRegion, Contains C r ∧ centerCheck (sixOf C) = true

def MixedCoverBox (R : Region) : Prop := ∀ r : Raw, In R (rawPoint r) → MixedCovered r

inductive MixedCert
  | old
  | stronger
  | analytic
  | dual
  | centered
  | split (i : Fin 8) (l r : MixedCert)

def mixedChecks (R : Region) : MixedCert → Bool
  | .old => fastStabilityChecks R .old
  | .stronger => fastStabilityChecks R .stronger
  | .analytic => fastStabilityChecks R .analytic
  | .dual => fastStabilityChecks R .dual
  | .centered => fastOpsCheck (sixOf (capsSharp R))
  | .split i l r => mixedChecks (cutBox R i).1 l && mixedChecks (cutBox R i).2 r

theorem mixed_cover_join {R : Region} {i : Fin 8}
    (L : MixedCoverBox (cutBox R i).1) (H : MixedCoverBox (cutBox R i).2) : MixedCoverBox R := by
  intro r hr
  rcases half_cover hr i with left | right
  · exact L r left
  · exact H r right

theorem mixedChecks_cover {R : Region} {t : MixedCert} (ok : mixedChecks R t = true) : MixedCoverBox R := by
  induction t generalizing R with
  | old =>
    intro r hr
    apply Or.inl
    exact stabilityChecks_cover (t:=DualCert.old) (by simpa only [mixedChecks,fastStabilityChecks_eq] using ok) r hr
  | stronger =>
    intro r hr
    apply Or.inl
    exact stabilityChecks_cover (t:=DualCert.stronger) (by simpa only [mixedChecks,fastStabilityChecks_eq] using ok) r hr
  | analytic =>
    intro r hr
    apply Or.inl
    exact stabilityChecks_cover (t:=DualCert.analytic) (by simpa only [mixedChecks,fastStabilityChecks_eq] using ok) r hr
  | dual =>
    intro r hr
    apply Or.inl
    exact stabilityChecks_cover (t:=DualCert.dual) (by simpa only [mixedChecks,fastStabilityChecks_eq] using ok) r hr
  | centered =>
    intro r hr
    exact Or.inr ⟨capsSharp R,capsSharp_contains hr,by simpa only [mixedChecks,fastOpsCheck_eq] using ok⟩
  | split i l r hl hr =>
    simp only [mixedChecks,Bool.and_eq_true] at ok
    exact mixed_cover_join (i:=i) (hl ok.1) (hr ok.2)

def scanMixed : ℕ → List Char → Option (MixedCert × List Char)
  | 0, _ => none
  | _+1, [] => none
  | n+1, c::cs =>
    if c == 'O' then some (.old, cs)
    else if c == 'R' then some (.stronger, cs)
    else if c == 'S' then some (.analytic, cs)
    else if c == 'U' then some (.dual, cs)
    else if c == 'D' then some (.centered, cs)
    else
      let axis := c.toNat - '0'.toNat
      if c.toNat < '0'.toNat then none else
      if h : axis < 8 then do
        let (a, rest) ← scanMixed n cs
        let (b, tail) ← scanMixed n rest
        return (.split ⟨axis,h⟩ a b,tail)
      else none

def packedMixed (R : Region) (s : String) : Bool :=
  match scanMixed 65 s.toList with
  | some (t,[]) => mixedChecks R t
  | _ => false

theorem packedMixed_cover {R : Region} {s : String} (ok : packedMixed R s = true) : MixedCoverBox R := by
  unfold packedMixed at ok
  split at ok
  · exact mixedChecks_cover ok
  · contradiction

theorem mixed_cover_to_unit (h : MixedCoverBox unit) : ∀ r : Raw, RawUnit r → MixedCovered r := by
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

#print axioms centerCheck_rational_law
#print axioms packedMixed_cover
#print axioms mixed_cover_to_unit
end
end SharpIntervals
