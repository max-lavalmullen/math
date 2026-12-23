import MathProofs.SequentialDyadicShiftedSegmentW35

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

def signedJetPanel (i : Fin 3) (negative : Bool) (a b w L Z : ℝ) :=
  ∫ u in (0:ℝ)..1, ∫ z in L..Z,
    variableSign negative (realAppendixKernel ⟨i.val,by omega⟩ a b w u z)

theorem signedJetPanel_adjacent (i : Fin 3) (negative : Bool) {a b w L C Z : ℝ}
    (hw : w ∈ Ioo 0 1) (hLC : L ≤ C) (hCZ : C ≤ Z) :
    signedJetPanel i negative a b w L C + signedJetPanel i negative a b w C Z =
      signedJetPanel i negative a b w L Z := by
  let F := fun u z ↦ variableSign negative (realAppendixKernel ⟨i.val,by omega⟩ a b w u z)
  have hF : Continuous (Function.uncurry F) := by
    have h := continuous_realAppendixKernel ⟨i.val,by omega⟩ a b w hw
    cases negative
    · exact h
    · exact h.neg
  have hU (u : ℝ) : Continuous (F u) := hF.comp (continuous_const.prodMk continuous_id)
  have hIC := intervalIntegrable_iterated_of_continuous (a:=0) (b:=1) (c:=L) (d:=C) zero_le_one hLC hF
  have hIZ := intervalIntegrable_iterated_of_continuous (a:=0) (b:=1) (c:=C) (d:=Z) zero_le_one hCZ hF
  change IntervalIntegrable (fun u ↦ ∫ z in L..C, F u z) volume 0 1 at hIC
  change IntervalIntegrable (fun u ↦ ∫ z in C..Z, F u z) volume 0 1 at hIZ
  change (∫ u in (0:ℝ)..1, ∫ z in L..C, F u z) + (∫ u in (0:ℝ)..1, ∫ z in C..Z, F u z) = _
  rw [←intervalIntegral.integral_add hIC hIZ]
  have H (u : ℝ) : (∫ z in L..C, F u z) + (∫ z in C..Z, F u z) = ∫ z in L..Z, F u z :=
    intervalIntegral.integral_add_adjacent_intervals ((hU u).intervalIntegrable L C) ((hU u).intervalIntegrable C Z)
  simp_rw [H]
  rfl

theorem signedJetPanel_upper_adjacent (i : Fin 3) (negative : Bool) {a b w L C Z v₁ v₂ : ℝ}
    (hw : w ∈ Ioo 0 1) (hLC : L ≤ C) (hCZ : C ≤ Z)
    (h₁ : signedJetPanel i negative a b w L C ≤ v₁) (h₂ : signedJetPanel i negative a b w C Z ≤ v₂) :
    signedJetPanel i negative a b w L Z ≤ v₁+v₂ := by
  rw [←signedJetPanel_adjacent i negative hw hLC hCZ]
  exact add_le_add h₁ h₂

#print axioms signedJetPanel_upper_adjacent
end
end MathProofs.SequentialRobustLearning
