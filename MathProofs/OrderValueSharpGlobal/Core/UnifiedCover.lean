import MathProofs.OrderValueSharpGlobal.Core.GeneralCover
import MathProofs.OrderValueSharpGlobal.Core.NoDivFormula
namespace SharpIntervals
open OrderValue OrderValueDyadic
noncomputable section

def eightOf (C : CapsRegion) : EightBox := ⟨C.b,C.ka,C.kx,C.ky,C.kz,C.kp,C.ku,C.kv⟩

/-- Boundary certificates use the explicitly represented cutoff slopes,
not a division by the gap of two means. Existing general numerical
covers remain unchanged. -/
def UnifiedCovered (r : Raw) : Prop := GeneralCovered r ∨
    ∃ C : CapsRegion, Contains C r ∧ noDivCheck (eightOf C) = true

def UnifiedCoverBox (R : Region) : Prop := ∀ r : Raw, In R (rawPoint r) → UnifiedCovered r

theorem general_to_unified {R : Region} (h : GeneralCoverBox R) : UnifiedCoverBox R :=
  fun r hr => Or.inl (h r hr)

theorem noDiv_cover {R : Region} (ok : noDivCheck (eightOf (capsSharp R)) = true) :
    UnifiedCoverBox R := fun r hr => Or.inr ⟨capsSharp R,capsSharp_contains hr,ok⟩

theorem unified_join {R : Region} {i : Fin 8}
    (L : UnifiedCoverBox (cutBox R i).1) (H : UnifiedCoverBox (cutBox R i).2) : UnifiedCoverBox R := by
  intro r hr
  rcases half_cover hr i with left | right
  · exact L r left
  · exact H r right

theorem unified_cover_to_unit (h : UnifiedCoverBox unit) : ∀ r : Raw, RawUnit r → UnifiedCovered r := by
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

#print axioms general_to_unified
#print axioms noDiv_cover
#print axioms unified_cover_to_unit
end
end SharpIntervals
