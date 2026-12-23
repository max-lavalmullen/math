import MathProofs.OrderValueSharpGlobal.Core.ProjectedCover
import MathProofs.OrderValueSharpGlobal.Core.PathRational
import MathProofs.OrderValueSharpGlobal.Core.ReverseRational
namespace SharpIntervals
open OrderValue OrderValueDyadic
noncomputable section

theorem pathCheck_rational_law {C : CapsRegion} {r : Raw} {n m l : ℕ}
    {X : Law n} {Y : Law m} {Z : Law l}
    (T : Contains C r) (U : RawUnit r) (M : Represents r X Y Z)
    (ok : pathCheck (sixOf C) = true) :
    12*(R3 X Y Z-H3 X Y Z)-((1769950275:ℝ)/10000000000)*(3*H3 X Y Z)≤0 := by
  apply pathCheck_rational_bare X Y Z (C:=sixOf C) (b:=r.b) (ka:=r.ka) (kx:=r.kx) (ky:=r.ky) (kz:=r.kz) (kp:=r.kp)
    T.b T.ka T.kx T.ky T.kz T.kp (model_a_nonneg U) M.hX M.hY M.hZ M.hx M.hy M.hz _ ok
  rw [M.hp]
  unfold Raw.p Raw.dp Raw.cb Raw.x Raw.a
  rw [mul_comm r.kp]

theorem reverseCheck_rational_law {C : CapsRegion} {r : Raw} {n m l : ℕ}
    {X : Law n} {Y : Law m} {Z : Law l}
    (T : Contains C r) (U : RawUnit r) (M : Represents r X Y Z)
    (ok : reverseCheck (sixOf C) = true) :
    12*(R3 X Y Z-H3 X Y Z)-((1769950275:ℝ)/10000000000)*(3*H3 X Y Z)≤0 := by
  apply reverseCheck_rational_bare X Y Z (C:=sixOf C) (b:=r.b) (ka:=r.ka) (kx:=r.kx) (ky:=r.ky) (kz:=r.kz) (kp:=r.kp)
    T.b T.ka T.kx T.ky T.kz T.kp (model_a_nonneg U) M.hX M.hY M.hZ M.hx M.hy M.hz _ ok
  rw [M.hp]
  unfold Raw.p Raw.dp Raw.cb Raw.x Raw.a
  rw [mul_comm r.kp]

/-- A cover with any certified actual-law numerical lemma can use the same
    normalized stability theorem. Future certificate algorithms need only
    prove this local interface, not duplicate global transfer machinery. -/
def NumericCovered (r : Raw) : Prop :=
  ∀ (n m l : ℕ) (X : Law n) (Y : Law m) (Z : Law l),
    RawUnit r → Represents r X Y Z →
    12*(R3 X Y Z-H3 X Y Z)-((1769950275:ℝ)/10000000000)*(3*H3 X Y Z)≤0

def GeneralCovered (r : Raw) : Prop := StabilityCovered r ∨ NumericCovered r

def GeneralCoverBox (R : Region) : Prop := ∀ r : Raw, In R (rawPoint r) → GeneralCovered r

theorem extended_to_general {R : Region} (h : ExtendedCoverBox R) : GeneralCoverBox R := by
  intro r hr
  rcases h r hr with (h | ⟨C,T,ok⟩) | ⟨C,T,ok⟩
  · exact Or.inl h
  · exact Or.inr (fun n m l X Y Z U M => centerCheck_rational_law T U M ok)
  · exact Or.inr (fun n m l X Y Z U M => reparamCheck_rational_law T U M ok)

theorem projected_path_cover {C : SixBox} {R : Region}
    (ok : pathCheck C = true) (incl : sixIn (sixOf (capsSharp R)) C = true) :
    GeneralCoverBox R := by
  intro r hr
  exact Or.inr (fun n m l X Y Z U M => pathCheck_rational_law (C:=promoteSix C R) (promote_contains hr incl) U M ok)

theorem projected_reverse_cover {C : SixBox} {R : Region}
    (ok : reverseCheck C = true) (incl : sixIn (sixOf (capsSharp R)) C = true) :
    GeneralCoverBox R := by
  intro r hr
  exact Or.inr (fun n m l X Y Z U M => reverseCheck_rational_law (C:=promoteSix C R) (promote_contains hr incl) U M ok)

theorem general_join {R : Region} {i : Fin 8}
    (L : GeneralCoverBox (cutBox R i).1) (H : GeneralCoverBox (cutBox R i).2) : GeneralCoverBox R := by
  intro r hr
  rcases half_cover hr i with left | right
  · exact L r left
  · exact H r right

theorem general_cover_to_unit (h : GeneralCoverBox unit) : ∀ r : Raw, RawUnit r → GeneralCovered r := by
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

#print axioms extended_to_general
#print axioms projected_path_cover
#print axioms projected_reverse_cover
#print axioms general_join
#print axioms general_cover_to_unit
end
end SharpIntervals
