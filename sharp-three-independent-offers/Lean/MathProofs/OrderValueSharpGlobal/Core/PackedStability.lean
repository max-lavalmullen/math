import MathProofs.OrderValueSharpGlobal.Core.StabilityActual
import MathProofs.OrderValueSharpGlobal.Core.PackedDual
namespace SharpIntervals
open OrderValue OrderValueDyadic
noncomputable def StabilityCovered (r : Raw) : Prop :=
  ∃ C : CapsRegion, DualLegacy C r ∨
    (Contains C r ∧ (strongLeaf C = true ∨ stabilityLeaf C = true ∨ dualLeaf C = true))

def StabilityCoverBox (R : Region) : Prop := ∀ r : Raw, In R (rawPoint r) → StabilityCovered r

def stabilityChecks (R : Region) : DualCert → Bool
  | .old => decide (0 ≤ tightMargin 10000000000 1769950275 (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) (R 6) (R 7))
  | .stronger => strongLeaf (capsSharp R)
  | .analytic => stabilityLeaf (capsSharp R)
  | .dual => dualLeaf (capsSharp R)
  | .split i l r => stabilityChecks (cutBox R i).1 l && stabilityChecks (cutBox R i).2 r

theorem stability_cover_join {R : Region} {i : Fin 8}
    (L : StabilityCoverBox (cutBox R i).1) (H : StabilityCoverBox (cutBox R i).2) : StabilityCoverBox R := by
  intro r hr
  rcases half_cover hr i with left | right
  · exact L r left
  · exact H r right

theorem stabilityChecks_cover {R : Region} {t : DualCert} (ok : stabilityChecks R t = true) :
    StabilityCoverBox R := by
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
    simp only [stabilityChecks,Bool.and_eq_true] at ok
    exact stability_cover_join (i:=i) (hl ok.1) (hr ok.2)

def packedStabilityChecks (R : Region) (s : String) : Bool :=
  match scan 65 s.toList with
  | some (t,[]) => stabilityChecks R t
  | _ => false

theorem packedStabilityChecks_cover {R : Region} {s : String} (h : packedStabilityChecks R s = true) :
    StabilityCoverBox R := by
  unfold packedStabilityChecks at h
  split at h
  · exact stabilityChecks_cover h
  · contradiction

#print axioms packedStabilityChecks_cover
end SharpIntervals
