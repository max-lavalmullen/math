import MathProofs.OrderValueSharpGlobal.Core.GeneralCover
import MathProofs.OrderValueSharpGlobal.Core.UnifiedCover
import MathProofs.OrderValueSharpGlobal.Core.DualSelectedFormula
namespace SharpIntervals
open OrderValue OrderValueDyadic
noncomputable section


/-- Boundary certificates use the explicitly represented cutoff slopes,
not a division by the gap of two means. Existing general numerical
covers remain unchanged. -/
def SelectedCovered (r : Raw) : Prop := GeneralCovered r ∨
    ∃ (C : CapsRegion) (M : DualMultipliers), Contains C r ∧ dualSelectedCheck (eightOf C) M = true

def SelectedCoverBox (R : Region) : Prop := ∀ r : Raw, In R (rawPoint r) → SelectedCovered r

theorem general_to_selected {R : Region} (h : GeneralCoverBox R) : SelectedCoverBox R :=
  fun r hr => Or.inl (h r hr)

theorem dualSelected_cover {R : Region} {M : DualMultipliers} (ok : dualSelectedCheck (eightOf (capsSharp R)) M = true) :
    SelectedCoverBox R := fun r hr => Or.inr ⟨capsSharp R,M,capsSharp_contains hr,ok⟩

theorem selected_join {R : Region} {i : Fin 8}
    (L : SelectedCoverBox (cutBox R i).1) (H : SelectedCoverBox (cutBox R i).2) : SelectedCoverBox R := by
  intro r hr
  rcases half_cover hr i with left | right
  · exact L r left
  · exact H r right

theorem selected_cover_to_unit (h : SelectedCoverBox unit) : ∀ r : Raw, RawUnit r → SelectedCovered r := by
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

#print axioms general_to_selected
#print axioms dualSelected_cover
#print axioms selected_cover_to_unit
end
end SharpIntervals
