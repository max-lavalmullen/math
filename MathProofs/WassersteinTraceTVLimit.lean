import MathProofs.WassersteinPartitionTail

/-! Uniform convergence on measurable tests from power-affinity convergence
and arbitrarily accurate finite continuity partitions. The Euclidean
construction of these partitions is a separate obligation. -/
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X J : Type*} [MeasurableSpace X] [Fintype J]

theorem cellAffinityReal_partition {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (C : J → Set X)
    (hcover : ⋃ j, C j = univ) (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hm : ∀ j, MeasurableSet (C j)) :
    cellAffinityReal β μ ν univ = ∑ j, cellAffinityReal β μ ν (C j) := by
  unfold cellAffinityReal
  rw [show cellAffinityMass β μ ν univ = ∑ j, cellAffinityMass β μ ν (C j) by
    unfold cellAffinityMass
    rw [← hcover, lintegral_iUnion hm hdisj,tsum_fintype],
    ENNReal.toReal_sum (fun _ _ ↦ cellAffinityMass_finite hβ hβ' μ ν _)]

theorem partition_deficit_tendsto {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μs : ℕ → Measure X) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμs : ∀ n, IsFiniteMeasure (μs n)) (C : J → Set X)
    (hcover : ⋃ j, C j = univ) (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hm : ∀ j, MeasurableSet (C j))
    (hcell : ∀ j, Tendsto (fun n ↦ (μs n).real (C j)) atTop (𝓝 (μ.real (C j))))
    (hent : Tendsto (fun n ↦ cellAffinityReal β (μs n) ν univ) atTop
      (𝓝 (cellAffinityReal β μ ν univ))) :
    Tendsto (fun n ↦ ∑ j, cellDeficit β (μs n) ν (C j)) atTop
      (𝓝 (∑ j, cellDeficit β μ ν (C j))) := by
  have hsum (σ : Measure X) [IsFiniteMeasure σ] :
      (∑ j, cellDeficit β σ ν (C j)) =
        (∑ j, cellWeight β σ ν (C j)) - cellAffinityReal β σ ν univ := by
    unfold cellDeficit
    rw [Finset.sum_sub_distrib, ← cellAffinityReal_partition hβ hβ' σ ν C hcover hdisj hm]
  have hw : Tendsto (fun n ↦ ∑ j, cellWeight β (μs n) ν (C j)) atTop
      (𝓝 (∑ j, cellWeight β μ ν (C j))) := by
    refine tendsto_finset_sum _ (fun j _ ↦ ?_)
    exact (((Real.continuous_rpow_const hβ.le).tendsto _).comp (hcell j)).mul_const _
  rw [hsum μ]
  refine (hw.sub hent).congr' (Eventually.of_forall fun n ↦ ?_)
  letI := hμs n
  exact (hsum (μs n)).symm

theorem strong_trace_from_continuity_partitions {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μs : ℕ → Measure X) (μ ν : Measure X) [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (hμs : ∀ n, IsProbabilityMeasure (μs n)) (hac : μ ≪ ν)
    (hent : Tendsto (fun n ↦ cellAffinityReal β (μs n) ν univ) atTop
      (𝓝 (cellAffinityReal β μ ν univ)))
    (hPart : ∀ δ > (0:ℝ), ∃ (k : ℕ) (C : Fin k → Set X),
      (⋃ j, C j = univ) ∧ Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧
      (∀ j, MeasurableSet (C j)) ∧ (∀ j, 0 < ν.real (C j)) ∧
      (∀ j, Tendsto (fun n ↦ (μs n).real (C j)) atTop (𝓝 (μ.real (C j)))) ∧
      (∑ j, cellDeficit β μ ν (C j)) < δ) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ A, MeasurableSet A →
      |(μs n).real A-μ.real A| < ε := by
  classical
  intro ε hε
  let η := ε/10
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨c,hc,hquant⟩ := quantitative_partition_uniformization (X:=X) hβ hβ' hη
  have ht := (density_tails_tendsto_zero μ ν).eventually_lt_const (show 0 < η/2 by positivity)
  obtain ⟨N,hN,hTail⟩ := ((eventually_ge_atTop (1:ℕ)).and ht).exists
  let M : ℝ := N
  have hM : 0 < M := by dsimp [M]; exact_mod_cast (show 0 < N by omega)
  let W := (2*M)^(1-β)/c
  have hW : 0 < W := div_pos (Real.rpow_pos_of_pos (by linarith) _) hc
  obtain ⟨k,C,hcover,hdisj,hMeas,hvol,hcell,hsmall⟩ := hPart (η/W) (div_pos hη hW)
  have hμfin (n) : IsFiniteMeasure (μs n) := by letI := hμs n; infer_instance
  have hdef := partition_deficit_tendsto hβ hβ' μs μ ν hμfin C hcover hdisj hMeas hcell hent
  have hdi := hdef.eventually_lt_const hsmall
  let B (j : Fin k) := ¬ μ.real (C j) ≤ M*ν.real (C j)
  have hBlim : (∑ j, if B j then μ.real (C j) else 0) ≤ η := by
    have h := highCellMass_uniform_tail μ ν hac C hdisj hMeas M hM.le
    have heq : (∑ j, if B j then μ.real (C j) else 0) = highCellMass μ ν C M := by
      unfold highCellMass
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : μ.real (C j) ≤ M*ν.real (C j) <;> simp [B,hj]
    rw [heq]
    have ht' : (∫ x in {x | M/2 < realDensity μ ν x}, realDensity μ ν x ∂ν) < η/2 := hTail
    linarith
  have hBg : Tendsto (fun n ↦ ∑ j, if B j then (μs n).real (C j) else 0) atTop
      (𝓝 (∑ j, if B j then μ.real (C j) else 0)) := by
    refine tendsto_finset_sum _ (fun j _ ↦ ?_)
    by_cases hj : B j
    · simpa [hj] using hcell j
    · simpa [hj] using (tendsto_const_nhds (x:=0))
  have hBt := hBg.eventually_lt_const (show (∑ j, if B j then μ.real (C j) else 0) < 2*η by linarith)
  have hGood : ∀ᶠ n in atTop, ∀ j, ¬ B j → (μs n).real (C j) ≤ 2*M*ν.real (C j) := by
    apply eventually_all.2
    intro j
    by_cases hj : B j
    · exact Eventually.of_forall fun _ h ↦ (h hj).elim
    · have hle : μ.real (C j) ≤ M*ν.real (C j) := by simpa [B] using hj
      have hs : μ.real (C j) < 2*M*ν.real (C j) := by nlinarith [mul_pos hM (hvol j)]
      filter_upwards [(hcell j).eventually_lt_const hs] with n hn _
      exact hn.le
  have hmass : Tendsto (fun n ↦ ∑ j, |(μs n).real (C j)-μ.real (C j)|) atTop (𝓝 0) := by
    have h := tendsto_finset_sum Finset.univ (fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) ↦
      ((hcell j).sub_const (μ.real (C j))).abs)
    simpa only [sub_self,abs_zero,Finset.sum_const_zero] using h
  have hmass' := hmass.eventually_lt_const hη
  filter_upwards [hdi,hBt,hGood,hmass'] with n hn hnb hg hnm
  letI := hμs n
  intro A hA
  have hhigh' (σ : Measure X) (hprop : ∀ j, ¬B j → σ.real (C j) ≤ 2*M*ν.real (C j)) :
      highCellMass σ ν C (2*M) ≤ ∑ j, if B j then σ.real (C j) else 0 := by
    unfold highCellMass
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : B j
    · simp only [hj,if_true]
      split_ifs
      · exact measureReal_nonneg
      · rfl
    · simp [hj,hprop j hj]
  have hhighμ := (hhigh' μ fun j hj ↦ by
    have hle : μ.real (C j) ≤ M*ν.real (C j) := by simpa [B] using hj
    nlinarith [mul_pos hM (hvol j)]).trans hBlim
  have hhighn := (hhigh' (μs n) hg).trans hnb.le
  have hqn := hquant (Fin k) (μs n) ν C hcover hdisj hMeas hvol (2*M) (by linarith) A hA
  have hqμ := hquant (Fin k) μ ν C hcover hdisj hMeas hvol (2*M) (by linarith) A hA
  have hn' := (lt_div_iff₀ hW).mp hn
  have hμ' := (lt_div_iff₀ hW).mp hsmall
  have hnW : (2*M)^(1-β)*(∑ j, cellDeficit β (μs n) ν (C j))/c < η := by
    rw [mul_comm (∑ j, cellDeficit β (μs n) ν (C j)) W] at hn'
    simpa only [W,div_mul_eq_mul_div] using hn'
  have hμW : (2*M)^(1-β)*(∑ j, cellDeficit β μ ν (C j))/c < η := by
    rw [mul_comm (∑ j, cellDeficit β μ ν (C j)) W] at hμ'
    simpa only [W,div_mul_eq_mul_div] using hμ'
  have hs := (uniformization_mass_stability (μs n) μ ν C A hvol).trans_lt hnm
  let a := (μs n).real A
  let b := uniformizedMass (μs n) ν C A
  let d := uniformizedMass μ ν C A
  let e := μ.real A
  have htri : |a-e| ≤ |a-b| + |b-d| + |e-d| := by
    calc
      _ ≤ |a-d|+|d-e| := abs_sub_le _ _ _
      _ ≤ |a-b|+|b-d|+|d-e| := add_le_add_right (abs_sub_le _ _ _) _
      _ = _ := by rw [abs_sub_comm d e]
  change |a-e| < ε
  have hηε : η = ε/10 := rfl
  linarith

#print axioms strong_trace_from_continuity_partitions

end
end WassersteinHarmonicMapUniqueness
