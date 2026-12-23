import MathProofs.OrderValueSharpGlobal.Core.MixedEvidence
import MathProofs.OrderValueSharpGlobal.Core.ReparamRational
namespace SharpIntervals
open OrderValue OrderValueDyadic
noncomputable section
theorem reparamCheck_rational_law {C : CapsRegion} {r : Raw} {n m l : ℕ}
    {X : Law n} {Y : Law m} {Z : Law l}
    (T : Contains C r) (U : RawUnit r) (M : Represents r X Y Z)
    (ok : reparamCheck (sixOf C) = true) :
    12*(R3 X Y Z-H3 X Y Z)-((1769950275:ℝ)/10000000000)*(3*H3 X Y Z)≤0 := by
  apply reparamCheck_rational_bare X Y Z (C:=sixOf C) (b:=r.b) (ka:=r.ka) (kx:=r.kx) (ky:=r.ky) (kz:=r.kz) (kp:=r.kp)
    T.b T.ka T.kx T.ky T.kz T.kp (model_a_nonneg U) M.hX M.hY M.hZ M.hx M.hy M.hz _ ok
  rw [M.hp]
  unfold Raw.p Raw.dp Raw.cb Raw.x Raw.a
  rw [mul_comm r.kp]

def ExtendedCovered (r : Raw) : Prop := MixedCovered r ∨
    ∃ C : CapsRegion, Contains C r ∧ reparamCheck (sixOf C) = true

def ExtendedCoverBox (R : Region) : Prop := ∀ r : Raw, In R (rawPoint r) → ExtendedCovered r

theorem extended_old {R : Region} (h : MixedCoverBox R) : ExtendedCoverBox R :=
  fun r hr => Or.inl (h r hr)

theorem extended_reparam {R : Region} (h : reparamCheck (sixOf (capsSharp R)) = true) :
    ExtendedCoverBox R := fun r hr => Or.inr ⟨capsSharp R,capsSharp_contains hr,h⟩

theorem extended_join {R : Region} {i : Fin 8}
    (L : ExtendedCoverBox (cutBox R i).1) (H : ExtendedCoverBox (cutBox R i).2) : ExtendedCoverBox R := by
  intro r hr
  rcases half_cover hr i with left | right
  · exact L r left
  · exact H r right

theorem extended_cover_to_unit (h : ExtendedCoverBox unit) : ∀ r : Raw, RawUnit r → ExtendedCovered r := by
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

#print axioms reparamCheck_rational_law
#print axioms extended_reparam
#print axioms extended_join
#print axioms extended_cover_to_unit
end
end SharpIntervals
