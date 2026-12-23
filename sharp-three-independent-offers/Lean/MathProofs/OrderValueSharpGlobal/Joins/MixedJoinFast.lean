import MathProofs.OrderValueSharpGlobal.Core.MixedCenteredCover
namespace SharpIntervals
open OrderValueDyadic

def regionEq (A B : Region) : Bool :=
  decide (∀ i : Fin 8, (A i).lo=(B i).lo ∧ (A i).hi=(B i).hi)

theorem regionEq_sound {A B : Region} (ok : regionEq A B = true) : A=B := by
  simp only [regionEq,decide_eq_true_eq] at ok
  funext i
  have H := ok i
  rcases hA : A i with ⟨al,ah⟩
  rcases hB : B i with ⟨bl,bh⟩
  rw [hA,hB] at H
  dsimp only at H
  rcases H with ⟨L,R⟩
  subst bl bh
  rfl

theorem mixed_join_checked {R L H : Region} {i : Fin 8}
    (l : regionEq (cutBox R i).1 L = true) (h : regionEq (cutBox R i).2 H = true)
    (A : MixedCoverBox L) (B : MixedCoverBox H) : MixedCoverBox R := by
  rw [←regionEq_sound l] at A
  rw [←regionEq_sound h] at B
  exact mixed_cover_join (i:=i) A B

#print axioms regionEq_sound
#print axioms mixed_join_checked
end SharpIntervals
