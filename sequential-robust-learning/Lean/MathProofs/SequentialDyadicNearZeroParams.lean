import MathProofs.SequentialDyadicNearZeroGrid
import MathProofs.SequentialDyadicShortLiteralValid

namespace MathProofs.SequentialRobustLearning.NearZero
open Set DyadicBox
open scoped BigOperators

def strengthBox (c : ℕ) : DyadicBox := (ratio c 20).hull (ratio (c+1:ℕ) 20)

theorem strengthBox_sound {a : ℝ} {c : ℕ} (ha : a ∈ Icc ((c:ℝ)/20) (((c:ℝ)+1)/20)) :
    (strengthBox c).Holds a := by
  apply holds_hull_between (holds_ratio _ _ (by norm_num)) (holds_ratio _ _ (by norm_num))
  · simpa only [Int.cast_natCast,Int.cast_ofNat] using ha.1
  · push_cast; exact ha.2

theorem strength_cover {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/5)) :
    ∃ c : Fin 4, a ∈ Icc (((c.val:ℕ):ℝ)/20) ((((c.val:ℕ):ℝ)+1)/20) := by
  by_cases h0 : a ≤ 1/20
  · refine ⟨0,?_⟩
    norm_num
    exact ⟨ha.1,h0⟩
  by_cases h1 : a ≤ 2/20
  · refine ⟨1,?_⟩
    norm_num
    exact ⟨le_of_not_ge h0,by linarith only [h1]⟩
  by_cases h2 : a ≤ 3/20
  · refine ⟨2,?_⟩
    norm_num
    exact ⟨by linarith only [h1],by linarith only [h2]⟩
  · refine ⟨3,?_⟩
    norm_num
    exact ⟨by linarith only [h2],ha.2⟩

theorem slope_neg_of_rows {a b w : ℝ} {c : ℕ}
    (ha : a ∈ Icc (0:ℝ) (1/5))
    (hc : a ∈ Icc ((c:ℝ)/20) (((c:ℝ)+1)/20))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000))
    (R : ℕ → DyadicBox)
    (hR : ∀ j < 16, stableFirstRow (strengthBox c) ShortLiterals.B ShortLiterals.W 16 56 j = some (R j))
    (hM : (panelStep 0 1 16 * panelStep 0 14 56) *
      (∑ j ∈ Finset.range 16, (R j).upper) + (72820:ℝ)/10^13 < 0) :
    deriv (fun A ↦ J A b w) a < 0 := by
  obtain ⟨hB,hW,hb0,hb',hw'⟩ := ShortLiterals.parameterBoxes hb hw
  have ha0 := ha.1
  have ha' : |a| ≤ 11/2 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have h := stableDarboux_jet_upper R (by decide : 0 < 16) (by decide : 0 < 56)
    (strengthBox_sound hc) hB hW ha0 hb0 ha' hb' hw' hR
  rw [(hasDerivAt_J_eval a b w hw').deriv]
  exact h.trans_lt hM

theorem sumRowUppers_eq (R : ℕ → DyadicBox) (n : ℕ) :
    (∑ j ∈ Finset.range n, (R j).upper) = ((∑ j ∈ Finset.range n, (R j).hi : ℤ):ℝ)/(scale:ℝ) := by
  simp only [upper,←Finset.sum_div,Int.cast_sum]

#print axioms slope_neg_of_rows
end MathProofs.SequentialRobustLearning.NearZero
