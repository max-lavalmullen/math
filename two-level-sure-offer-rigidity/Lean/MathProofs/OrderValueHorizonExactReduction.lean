import MathProofs.OrderValueHorizonPanels
namespace OrderValue
open MeasureTheory
noncomputable section

/-- Agreement at the mean and the complete horizon panel implies
agreement at every revealed continuation, including the empty list. -/
theorem match_revealed_cutoff {n : ℕ} (F G : Fin n→ℝ→ℝ)
    (h0 : ∀ i,G i 0=F i 0)
    (hp : ∀ i t,t∈horizonPanel F i→G i t=F i t)
    (i : Fin n) (L : List (Fin n)) (hn : L.Nodup) (hi : i∉L) :
    G i (revealedStage F L)=F i (revealedStage F L) := by
  classical
  by_cases h : L=[]
  · subst L; exact h0 i
  · apply hp
    unfold horizonPanel
    exact Finset.mem_union_left _ (revealed_mem_panel F i L hn hi h)

/-- The hidden continuation on no labels is the terminal cutoff and
that on one label is already a revealed-panel cutoff. -/
theorem match_hidden_cutoff {n : ℕ} (F G : Fin n→ℝ→ℝ)
    (h0 : ∀ i,G i 0=F i 0)
    (hp : ∀ i t,t∈horizonPanel F i→G i t=F i t)
    (i : Fin n) (S : Finset (Fin n)) (hi : i∉S) :
    G i (hiddenStage F S.card S)=F i (hiddenStage F S.card S) := by
  classical
  by_cases h : S.card=0
  · have E := Finset.card_eq_zero.1 h
    subst S
    simpa [hiddenStage] using h0 i
  by_cases h' : S.card=1
  · obtain ⟨j,rfl⟩ := Finset.card_eq_one.1 h'
    have ne : i≠j := by simpa using hi
    have H := match_revealed_cutoff F G h0 hp i [j] (by simp) (by simp [ne])
    simpa [hiddenStage,revealedStage] using H
  · apply hp
    unfold horizonPanel
    exact Finset.mem_union_right _ (hidden_mem_panel F i S hi (by omega))

theorem revealedStage_eq_of_horizonPanel {n : ℕ} (F G : Fin n→ℝ→ℝ)
    (h0 : ∀ i,G i 0=F i 0) (hp : ∀ i t,t∈horizonPanel F i→G i t=F i t)
    (L : List (Fin n)) (hn : L.Nodup) :
    revealedStage G L=revealedStage F L := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    obtain ⟨notmem,nodup⟩ := List.nodup_cons.1 hn
    simp only [revealedStage]
    rw [ih nodup]
    exact match_revealed_cutoff F G h0 hp i L nodup notmem

theorem hiddenStage_eq_of_horizonPanel {n : ℕ} (F G : Fin n→ℝ→ℝ)
    (h0 : ∀ i,G i 0=F i 0) (hp : ∀ i t,t∈horizonPanel F i→G i t=F i t)
    (S : Finset (Fin n)) :
    hiddenStage G S.card S=hiddenStage F S.card S := by
  have all (k : ℕ) : ∀ T : Finset (Fin n), T.card=k → hiddenStage G k T=hiddenStage F k T := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro T hc
      cases k with
      | zero => rfl
      | succ k =>
        simp only [hiddenStage]
        apply congrArg (fun z : ℝ => z/(T.card:ℝ))
        apply Finset.sum_congr rfl
        intro i hi
        have c : (T.erase i).card=k := by rw [Finset.card_erase_of_mem hi,hc]; omega
        rw [ih k (Nat.lt_succ_self k) (T.erase i) c]
        have r := match_hidden_cutoff F G h0 hp i (T.erase i) (Finset.notMem_erase _ _)
        simpa only [c] using r
  exact all S.card S rfl

theorem order_values_eq_of_horizonPanel {n : ℕ} (F G : Fin n→ℝ→ℝ)
    (h0 : ∀ i,G i 0=F i 0) (hp : ∀ i t,t∈horizonPanel F i→G i t=F i t) :
    hiddenOrder G=hiddenOrder F ∧ revealedOrder G=revealedOrder F := by
  constructor
  · unfold hiddenOrder
    simpa only [Finset.card_univ,Fintype.card_fin] using
      hiddenStage_eq_of_horizonPanel F G h0 hp Finset.univ
  · unfold revealedOrder
    apply congrArg (fun z : ℝ => z/(n.factorial:ℝ))
    apply congrArg List.sum
    apply List.map_congr_left
    intro L hL
    have hperm := List.mem_permutations.1 hL
    have hn : L.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList _)
    exact revealedStage_eq_of_horizonPanel F G h0 hp L hn

theorem sharpPanelSize_mono : Monotone sharpPanelSize := by
  intro a b hab
  unfold sharpPanelSize
  omega

/-- Exact reduction for every finite number of independent nonnegative
integrable offers. The universal a priori support bound is the sharp
generic panel size at the combinatorial count of continuations. -/
theorem integral_horizon_exact_reduction {n : ℕ}
    (Ω : Fin n→Type*) [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (X : ∀ i, Ω i→ℝ)
    (hx : ∀ i, Measurable (X i)) (ix : ∀ i, Integrable (X i) (P i))
    (px : ∀ i, ∀ᵐ x ∂P i, 0≤X i x) :
    let F (i : Fin n) := integralStage (P i) (X i)
    ∃ (m : Fin n→ℕ) (Y : (i : Fin n)→Law (m i)),
      (∀ i,m i ≤ sharpPanelSize (horizonPanelBound n)) ∧
      (∀ i,mu (Y i)=F i 0) ∧
      hiddenOrder (fun i => stop (Y i))=hiddenOrder F ∧
      revealedOrder (fun i => stop (Y i))=revealedOrder F := by
  classical
  dsimp only
  let F (i : Fin n) := integralStage (P i) (X i)
  let t (i : Fin n) := (horizonPanel F i).toList
  choose Y M H using fun i => integral_stage_sharp_any_panel_ae (P i) (X i)
    (hx i) (ix i) (px i) (fun j : Fin (t i).length => (t i).get j)
  let G (i : Fin n) := stop (Y i)
  have C (i : Fin n) : G i 0=F i 0 := (stop_zero_eq (Y i)).trans (M i)
  have E (i : Fin n) (u : ℝ) (hu : u∈horizonPanel F i) : G i u=F i u := by
    have ht : u∈t i := by simpa [t] using hu
    obtain ⟨j,hj⟩ := List.mem_iff_get.1 ht
    rw [←hj]
    exact H i j
  have V := order_values_eq_of_horizonPanel F G C E
  refine ⟨fun i => sharpPanelSize (t i).length,Y,?_,M,V.1,V.2⟩
  intro i
  apply sharpPanelSize_mono
  simpa [t] using horizon_panel_card F i

/-- Fixed horizon panel bounds recover four points for three offers
and eleven for four, and provide exact upper bounds for larger n. -/
theorem horizon_panel_examples :
    sharpPanelSize (horizonPanelBound 2)=2 ∧
    sharpPanelSize (horizonPanelBound 3)=4 ∧
    sharpPanelSize (horizonPanelBound 4)=11 ∧
    sharpPanelSize (horizonPanelBound 5)=39 ∧
    sharpPanelSize (horizonPanelBound 6)=177 := by decide +kernel

#print axioms match_revealed_cutoff
#print axioms match_hidden_cutoff
#print axioms revealedStage_eq_of_horizonPanel
#print axioms hiddenStage_eq_of_horizonPanel
#print axioms order_values_eq_of_horizonPanel
#print axioms sharpPanelSize_mono
#print axioms integral_horizon_exact_reduction
#print axioms horizon_panel_examples
end
end OrderValue
