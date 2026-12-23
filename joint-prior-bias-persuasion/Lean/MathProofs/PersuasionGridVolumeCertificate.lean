import MathProofs.PersuasionAffineVolumeBrackets

/-! A finite volume certificate from rational cells: test affine margins
only at chosen representatives, with an explicit verified cell error.
The bracket uses a.e.-disjoint cells, so shared faces are harmless. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory Filter
open scoped Topology ENNReal BigOperators
noncomputable section

variable {E J K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype J] [Fintype K]

def gridInnerLabelSet (f : J → E →ᵃ[ℝ] ℝ) (center : K → E) (err : ℝ) : Finset K := by
  classical
  exact Finset.univ.filter fun k ↦ ∀ j, err≤f j (center k)

def gridOuterLabelSet (f : J → E →ᵃ[ℝ] ℝ) (center : K → E) (err : ℝ) : Finset K := by
  classical
  exact Finset.univ.filter fun k ↦ ∀ j, -err≤f j (center k)

def gridUnion (cells : K → Set E) (L : Finset K) : Set E :=
  ⋃ k ∈ L,cells k

theorem grid_margin_volume_bracket
    (D : Set E) (f : J → E →ᵃ[ℝ] ℝ) (cells : K → Set E) (center : K → E)
    (hcover : D=⋃ k,cells k) (err : ℝ) (he : 0≤err)
    (herr : ∀ k x, x∈cells k → ∀ j, |f j x-f j (center k)|≤err) :
    affineMarginSlice D f (2*err)⊆gridUnion cells (gridInnerLabelSet f center err) ∧
    gridUnion cells (gridInnerLabelSet f center err)⊆affineMarginSlice D f 0 ∧
    affineMarginSlice D f 0⊆gridUnion cells (gridOuterLabelSet f center err) ∧
    gridUnion cells (gridOuterLabelSet f center err)⊆affineMarginSlice D f (-(2*err)) := by
  classical
  have hD (k : K) : cells k⊆D := by rw [hcover]; exact subset_iUnion cells k
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    have h := hx.1
    rw [hcover,mem_iUnion] at h
    obtain ⟨k,hxk⟩ := h
    apply mem_iUnion.2
    refine ⟨k,mem_iUnion.2 ⟨?_,hxk⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,fun j ↦ ?_⟩
    linarith [hx.2 j,(abs_le.mp (herr k x hxk j)).2]
  · intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    obtain ⟨hk',hxk⟩ := mem_iUnion.mp hk
    refine ⟨hD k hxk,fun j ↦ ?_⟩
    have hm := (Finset.mem_filter.mp hk').2 j
    linarith [(abs_le.mp (herr k x hxk j)).1]
  · intro x hx
    have h := hx.1
    rw [hcover,mem_iUnion] at h
    obtain ⟨k,hxk⟩ := h
    apply mem_iUnion.2
    refine ⟨k,mem_iUnion.2 ⟨?_,hxk⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,fun j ↦ ?_⟩
    linarith [hx.2 j,(abs_le.mp (herr k x hxk j)).2]
  · intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    obtain ⟨hk',hxk⟩ := mem_iUnion.mp hk
    refine ⟨hD k hxk,fun j ↦ ?_⟩
    have hm := (Finset.mem_filter.mp hk').2 j
    linarith [(abs_le.mp (herr k x hxk j)).1]

theorem grid_union_exact_measure (μ : Measure E) (cells : K → Set E) (L : Finset K)
    (hm : ∀ k, MeasurableSet (cells k))
    (hd : Pairwise (fun k l ↦ AEDisjoint μ (cells k) (cells l))) :
    μ (gridUnion cells L)=∑ k∈L,μ (cells k) := by
  exact measure_biUnion_finset₀
    (fun _ _ _ _ h ↦ hd h)
    (fun k _ ↦ (hm k).nullMeasurableSet)

theorem successive_grid_enclosures_converge_in_width
    {W : ℕ → Type*} [∀ n,Fintype (W n)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (D : Set E) (hD : MeasurableSet D) (hfin : μ D≠∞)
    (f : J → E →ᵃ[ℝ] ℝ) (hn : ∀ j, ∃ x, f j x≠0)
    (cells : (n:ℕ) → W n → Set E) (center : (n:ℕ) → W n → E) (err : ℕ → ℝ)
    (hcover : ∀ n, D=⋃ k,cells n k) (he : ∀ n, 0<err n)
    (hmono : Antitone err) (hlim : Tendsto err atTop (𝓝 0))
    (hbound : ∀ n k x, x∈cells n k → ∀ j, |f j x-f j (center n k)|≤err n)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop,
      μ.real (gridUnion (cells n) (gridOuterLabelSet f (center n) (err n)))-
        μ.real (gridUnion (cells n) (gridInnerLabelSet f (center n) (err n))) < ε := by
  let δ := fun n ↦ 2*err n
  have hδm : Antitone δ := fun _ _ h ↦ mul_le_mul_of_nonneg_left (hmono h) (by norm_num)
  have hδp : ∀ n, 0<δ n := fun n ↦ mul_pos (by norm_num) (he n)
  have hδl : Tendsto δ atTop (𝓝 0) := by
    have H : Tendsto (fun _ : ℕ ↦ (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    simpa only [mul_zero] using H.mul hlim
  filter_upwards [affine_volume_bracket_gap_eventually_small μ D hD hfin f hn δ hδm hδp hδl ε hε]
    with n hgood
  have ⟨hL,hI,hO,hU⟩ := grid_margin_volume_bracket D f (cells n) (center n) (hcover n) (err n)
    (he n).le (hbound n)
  have hupper : μ (affineMarginSlice D f (-(δ n)))≠∞ :=
    ne_of_lt ((measure_mono (fun _ hx ↦ hx.1)).trans_lt (lt_top_iff_ne_top.mpr hfin))
  have hlower : μ (gridUnion (cells n) (gridInnerLabelSet f (center n) (err n)))≠∞ :=
    ne_of_lt ((measure_mono (hI.trans (fun _ hx ↦ hx.1))).trans_lt (lt_top_iff_ne_top.mpr hfin))
  have HL := measureReal_mono hL hlower (μ:=μ)
  have HU := measureReal_mono hU hupper (μ:=μ)
  dsimp [δ] at hgood
  linarith

#print axioms grid_margin_volume_bracket
#print axioms grid_union_exact_measure
#print axioms successive_grid_enclosures_converge_in_width

end
end JointPriorBiasPersuasion
