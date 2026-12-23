import MathProofs.OrderValueGenericPanelLower
namespace OrderValue
noncomputable section

/-- No uniformly smaller support bound suffices for arbitrary
mean-plus-k-strike panels, including k=0. The witnesses use strikes 1,...,k. -/
theorem sharp_panel_all_k (k : ℕ) :
    ∃ X : Law (sharpPanelSize k), ¬∃ Y : Law (sharpPanelSize k-1),
      ∀ j : Fin (k+1), stop Y (j.val:ℝ)=stop X (j.val:ℝ) := by
  by_cases z : k=0
  · subst k
    change ∃ X : Law 1, ¬∃ Y : Law 0, ∀ j : Fin 1, stop Y (j.val:ℝ)=stop X (j.val:ℝ)
    refine ⟨⟨fun _ => 1,fun _ => 0,fun _ => by norm_num,fun _ => by norm_num,by simp⟩,?_⟩
    rintro ⟨Y,_⟩
    have H := Y.mass
    simp at H
  · by_cases even : k%2=0
    · obtain ⟨m,hm⟩ : ∃ m : ℕ,k=2*m+2 := ⟨k/2-1,by omega⟩
      subst k
      have E : sharpPanelSize (2*m+2)=m+2 := by unfold sharpPanelSize; omega
      have E' : m+2-1=m+1 := by omega
      rw [E,E']
      exact even_positive_panel_sharp m
    · obtain ⟨m,hm⟩ : ∃ m : ℕ,k=2*m+1 := ⟨k/2,by omega⟩
      subst k
      have E : sharpPanelSize (2*m+1)=m+2 := by unfold sharpPanelSize; omega
      have E' : m+2-1=m+1 := by omega
      rw [E,E']
      exact odd_panel_sharp m

#print axioms sharp_panel_all_k
end
end OrderValue
