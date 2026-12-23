import MathProofs.SequentialOptimalContactBound
import MathProofs.SequentialTwoContactGeometry
import MathProofs.SequentialFirstBitWeight

/-! Positive two-atom optimal priors cannot differ if their common minimax
report has strict concavity on the interior contact interval. -/
open Set Filter MeasureTheory
open MathProofs.SequentialFiniteSaddle
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem twoPointPrior_mass_zero {a v : ℝ} (ha : a ≠ 0) :
    twoPointPrior a v {0} = ENNReal.ofReal (1-v) := by
  simp [twoPointPrior,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply',ha,smul_eq_mul]

theorem twoPointPrior_mass_pos_point {a v : ℝ} (ha : a ≠ 0) :
    twoPointPrior a v {a} = ENNReal.ofReal v := by
  simp [twoPointPrior,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply',Ne.symm ha,smul_eq_mul]

theorem ae_at_positive_atom {μ : Measure ℝ} {x : ℝ} {p : ℝ → Prop}
    (hμ : μ {x} ≠ 0) (hp : ∀ᵐ y ∂μ, p y) : p x := by
  by_contra h
  have hn := ae_iff.mp hp
  exact hμ (measure_mono_null (fun y hy ↦ by rwa [mem_singleton_iff.mp hy]) hn)

theorem zero_atom_count_mass_pos {T : ℕ} (hT : 0 < T) {a v : ℝ}
    (ha : a ≠ 0) (hv : v < 1) (hμ : FinitePrior (twoPointPrior a v))
    (j : CountIndex T) :
    0 < mass (priorMoments T (twoPointPrior a v)) j := by
  let μ := twoPointPrior a v
  letI : IsProbabilityMeasure μ := hμ.1
  have hs : 0 < Real.sqrt (T:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
  have hZ : μ.real {0} = 1-v := by rw [Measure.real,twoPointPrior_mass_zero ha,ENNReal.toReal_ofReal (by linarith)]
  have hsub : {0} ⊆ finiteScaledBandSet T 0 0 := by
    intro x hx
    rw [mem_singleton_iff.mp hx]
    simp [finiteScaledBandSet]
  exact interior_band_pos_count_mass hT hμ le_rfl hs
    ((show 0 < μ.real {0} by rw [hZ]; linarith).trans_le (measureReal_mono hsub)) j

theorem finite_twoAtom_eq_of_strict_contact {T : ℕ} (hT : 0 < T)
    {d : ℕ → ℕ → ℝ} (hd : worstCountRisk T d = finiteValue T)
    {l r a b v w : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hv : v ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1)
    (ha' : a * Real.sqrt (T:ℝ) ∈ Icc l r) (hb' : b * Real.sqrt (T:ℝ) ∈ Icc l r)
    (hr : r ≤ Real.sqrt (T:ℝ)) (hl : 0 ≤ l)
    (hC : StrictConcaveOn ℝ (Icc l r) (fun x ↦ finiteRisk T (localAccuracy T x) d))
    (hA : isFiniteOptimalPrior T (twoPointPrior a v))
    (hB : isFiniteOptimalPrior T (twoPointPrior b w)) :
    a = b ∧ v = w := by
  have hs : 0 < Real.sqrt (T:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
  have hSA : twoPointPrior a v {a} ≠ 0 := by
    rw [twoPointPrior_mass_pos_point ha]
    exact (ENNReal.ofReal_pos.mpr hv.1).ne'
  have hSB : twoPointPrior b w {b} ≠ 0 := by
    rw [twoPointPrior_mass_pos_point hb]
    exact (ENNReal.ofReal_pos.mpr hw.1).ne'
  have hRa := (ae_at_positive_atom hSA (finite_optimal_prior_on_contacts T _ hA.1 hA.2 d hd)).2
  have hRb := (ae_at_positive_atom hSB (finite_optimal_prior_on_contacts T _ hB.1 hB.2 d hd)).2
  have hF (x : ℝ) : localAccuracy T (x*Real.sqrt (T:ℝ)) = x :=
    mul_div_cancel_right₀ _ hs.ne'
  have hA' : finiteRisk T (localAccuracy T (a*Real.sqrt (T:ℝ))) d = finiteValue T := by rwa [hF]
  have hB' : finiteRisk T (localAccuracy T (b*Real.sqrt (T:ℝ))) d = finiteValue T := by rwa [hF]
  have hUB (z : ℝ) (hz : z ∈ Icc l r) : finiteRisk T (localAccuracy T z) d ≤ finiteValue T := by
    refine (worstCountRisk_bounds T d _ ?_).trans_eq hd
    exact ⟨div_nonneg (hl.trans hz.1) hs.le,(div_le_one hs).mpr (hz.2.trans hr)⟩
  have hab := mul_right_cancel₀ hs.ne' (unique_maximizer_on_strictConcave hC hUB ha' hb' hA' hB')
  subst b
  have hD₁ := finite_optimal_Bayes_eq_minimax hT hA hd (zero_atom_count_mass_pos hT ha hv.2 hA.1)
  have hD₂ := finite_optimal_Bayes_eq_minimax hT hB hd (zero_atom_count_mass_pos hT ha hw.2 hB.1)
  have ht : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl,hT⟩
  exact ⟨rfl,finiteBayes_twoPoint_weight_identified ha ⟨hv.1.le,hv.2.le⟩ ⟨hw.1.le,hw.2.le⟩
    ((hD₁ 1 ht 1 le_rfl).symm.trans (hD₂ 1 ht 1 le_rfl))⟩

#print axioms finite_twoAtom_eq_of_strict_contact
end
end MathProofs.SequentialRobustLearning
