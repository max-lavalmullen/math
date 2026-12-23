import MathProofs.OrderValueSharpGlobal.Core.GeneralCover
import MathProofs.OrderValueSharpGlobal.Core.UnifiedCover
import MathProofs.OrderValueSharpGlobal.Core.SelectedCover
import MathProofs.OrderValueSharpGlobal.Core.DualSelectedFastFormula
namespace SharpIntervals
open OrderValue OrderValueDyadic
noncomputable section


/-- Boundary certificates use the explicitly represented cutoff slopes,
not a division by the gap of two means. Existing general numerical
covers remain unchanged. -/
def HybridCovered (r : Raw) : Prop := GeneralCovered r ∨
    ∃ (C : CapsRegion) (M : DualMultipliers), Contains C r ∧ (dualSelectedCheck (eightOf C) M = true ∨ dualSelectedFastCheck (eightOf C) M = true)

def HybridCoverBox (R : Region) : Prop := ∀ r : Raw, In R (rawPoint r) → HybridCovered r

theorem general_to_hybrid {R : Region} (h : GeneralCoverBox R) : HybridCoverBox R :=
  fun r hr => Or.inl (h r hr)

theorem dualSelected_hybrid_cover {R : Region} {M : DualMultipliers} (ok : dualSelectedCheck (eightOf (capsSharp R)) M = true) :
    HybridCoverBox R := fun r hr => Or.inr ⟨capsSharp R,M,capsSharp_contains hr,Or.inl ok⟩

theorem dualSelectedFast_hybrid_cover {R : Region} {M : DualMultipliers}
    (ok : dualSelectedFastCheck (eightOf (capsSharp R)) M = true) :
    HybridCoverBox R := fun r hr => Or.inr ⟨capsSharp R,M,capsSharp_contains hr,Or.inr ok⟩

theorem selected_to_hybrid {R : Region} (h : SelectedCoverBox R) : HybridCoverBox R := by
  intro r hr
  rcases h r hr with H | ⟨C,M,I,K⟩
  · exact Or.inl H
  · exact Or.inr ⟨C,M,I,Or.inl K⟩
#print axioms dualSelectedFast_hybrid_cover
#print axioms selected_to_hybrid

theorem hybrid_join {R : Region} {i : Fin 8}
    (L : HybridCoverBox (cutBox R i).1) (H : HybridCoverBox (cutBox R i).2) : HybridCoverBox R := by
  intro r hr
  rcases half_cover hr i with left | right
  · exact L r left
  · exact H r right

theorem hybrid_cover_to_unit (h : HybridCoverBox unit) : ∀ r : Raw, RawUnit r → HybridCovered r := by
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

#print axioms general_to_hybrid
#print axioms dualSelected_hybrid_cover
#print axioms hybrid_cover_to_unit
end
end SharpIntervals
