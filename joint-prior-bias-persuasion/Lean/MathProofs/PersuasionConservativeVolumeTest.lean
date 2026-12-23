import MathProofs.PersuasionContractionVolume

/-! Use a lower rational volume for every candidate and an upper
rational volume for the whole domain. Conservative acceptance is
sound, and leaves spare tolerance for the fixed good template. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {E A : Type*} [MeasurableSpace E]

theorem conservative_real_volume_certificate_sound (μ : Measure E) (D : Set E) (S : Finset A)
    (C Q : A → Set E) (lo : A → ℝ) (up ε : ℝ)
    (hε : 0≤ε) (hfin : μ D≠∞) (hcover : D=⋃ a∈S,C a)
    (hdisj : Set.Pairwise (↑S:Set A) (fun a b ↦ AEDisjoint μ (C a) (C b)))
    (hC : ∀ a∈S, MeasurableSet (C a)) (hQ : ∀ a∈S, MeasurableSet (Q a))
    (hsub : ∀ a∈S, Q a⊆C a) (hlo : ∀ a∈S, lo a≤μ.real (Q a))
    (hup : μ.real D≤up) (hpassed : up≤(∑ a∈S,lo a)+ε) :
    ∀ a∈S, μ.real (C a\Q a)≤ε := by
  have hfinQ (a : A) (ha : a∈S) : μ (Q a)≠∞ := by
    have hsubD : Q a⊆D := (hsub a ha).trans (by rw [hcover]; exact subset_biUnion_of_mem ha)
    exact ne_of_lt ((measure_mono hsubD).trans_lt (lt_top_iff_ne_top.mpr hfin))
  have hsum : (∑ a∈S,μ (Q a))≠∞ := ENNReal.sum_ne_top.2 hfinQ
  have ht : (∑ a∈S,μ (Q a))+ENNReal.ofReal ε≠∞ := ENNReal.add_ne_top.2 ⟨hsum,ENNReal.ofReal_ne_top⟩
  have hc : μ D≤(∑ a∈S,μ (Q a))+ENNReal.ofReal ε := by
    apply (ENNReal.toReal_le_toReal hfin ht).1
    rw [ENNReal.toReal_add hsum ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hε,
      ENNReal.toReal_sum hfinQ]
    exact hup.trans (hpassed.trans (add_le_add_right (Finset.sum_le_sum hlo) ε))
  have H := cell_volume_certificate_sound μ D S C Q (ENNReal.ofReal ε) hfin hcover hdisj hC hQ hsub hc
  intro a ha
  have G := ENNReal.toReal_mono ENNReal.ofReal_ne_top (H a ha)
  change μ.real (C a\Q a)≤(ENNReal.ofReal ε).toReal at G
  rwa [ENNReal.toReal_ofReal hε] at G

theorem conservative_volume_test_passes_with_slack (μ : Measure E) (D : Set E)
    (S : Finset A) (Q : A → Set E) (lo : A → ℝ) (up ε : ℝ)
    (hnear : μ.real D≤(∑ a∈S,μ.real (Q a))+ε/2)
    (hlower : (∑ a∈S,μ.real (Q a))-(∑ a∈S,lo a)≤ε/4)
    (hupper : up-μ.real D≤ε/4) :
    up≤(∑ a∈S,lo a)+ε := by linarith

#print axioms conservative_real_volume_certificate_sound
#print axioms conservative_volume_test_passes_with_slack

end
end JointPriorBiasPersuasion
