import MathProofs.OrderValueRareCellMean

namespace OrderValue
open MeasureTheory Filter Set Function
noncomputable section

/-- A finite measurable partition compresses an integrable offer exactly
at all thresholds that do not cut any of its cells. -/
theorem partition_preserves_stop_panel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (iy : Integrable Y P) (py : ∀ x, 0≤Y x)
    {n : ℕ} (s : Fin n → Set Ω) (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Disjoint on s)) (cover : (⋃ i,s i)=Set.univ) :
    ∃ X : Law n, ∀ t : ℝ,
      (∀ i, (∀ x∈s i, t≤Y x) ∨ (∀ x∈s i, Y x≤t)) →
      stop X t=integralStage P Y t := by
  let w := fun i => (P (s i)).toReal
  let z := fun i => (∫ x in s i,Y x ∂P)/w i
  have mass : ∑ i,w i=1 := by
    unfold w
    rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top P (s i)),← tsum_fintype]
    rw [← measure_iUnion hd hs,cover]
    simp
  let X : Law n := ⟨w,z,fun _ => ENNReal.toReal_nonneg,
    fun _ => div_nonneg (integral_nonneg py) ENNReal.toReal_nonneg,mass⟩
  refine ⟨X,?_⟩
  intro t cut
  have S : P = ∑ i,P.restrict (s i) := by
    have E := Measure.restrict_iUnion (μ:=P) hd hs
    rwa [cover,Measure.restrict_univ, Measure.sum_fintype] at E
  change (∑ i, w i*max (z i) t) = ∫ x,max (Y x) t ∂P
  calc
    _ = ∑ i, ∫ x in s i,max (Y x) t ∂P :=
      Finset.sum_congr rfl (fun i _ => cell_mean_preserves_stop P Y iy (s i) (hs i) t (cut i))
    _ = _ := by
      conv_rhs => rw [S]
      symm
      exact integral_finset_sum_measure (fun i _ => (integrable_stage_max P iy t).integrableOn)

#print axioms partition_preserves_stop_panel
end
end OrderValue
