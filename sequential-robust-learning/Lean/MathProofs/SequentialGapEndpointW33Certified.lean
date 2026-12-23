import MathProofs.SequentialGapEndpointW33Group0
import MathProofs.SequentialGapEndpointW33Group1
import MathProofs.SequentialGapEndpointW33Group2
import MathProofs.SequentialGapEndpointW33Group3
import MathProofs.SequentialGapEndpointW33Group4
import MathProofs.SequentialGapEndpointW33Group5
import MathProofs.SequentialGapEndpointW33Group6
import MathProofs.SequentialGapEndpointW33Group7

open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning.EndpointW33
open DyadicBox
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

private theorem checked (j : ℕ) (hj : j < 128) :
    gapEndpointCell B W (weightPanelBox 6 128 j) = some (P j) := by
  by_cases h0 : j < 16
  · have h := group0 ⟨j-0,by omega⟩
    have he : 0+(j-0) = j := by omega
    exact (by simpa only [he] using h)
  by_cases h1 : j < 32
  · have h := group1 ⟨j-16,by omega⟩
    have he : 16+(j-16) = j := by omega
    exact (by simpa only [he] using h)
  by_cases h2 : j < 48
  · have h := group2 ⟨j-32,by omega⟩
    have he : 32+(j-32) = j := by omega
    exact (by simpa only [he] using h)
  by_cases h3 : j < 64
  · have h := group3 ⟨j-48,by omega⟩
    have he : 48+(j-48) = j := by omega
    exact (by simpa only [he] using h)
  by_cases h4 : j < 80
  · have h := group4 ⟨j-64,by omega⟩
    have he : 64+(j-64) = j := by omega
    exact (by simpa only [he] using h)
  by_cases h5 : j < 96
  · have h := group5 ⟨j-80,by omega⟩
    have he : 80+(j-80) = j := by omega
    exact (by simpa only [he] using h)
  by_cases h6 : j < 112
  · have h := group6 ⟨j-96,by omega⟩
    have he : 96+(j-96) = j := by omega
    exact (by simpa only [he] using h)
  have h := group7 ⟨j-112,by omega⟩
  have he : 112+(j-112) = j := by omega
  exact (by simpa only [he] using h)

private theorem sum_lo : (∑ j ∈ Finset.range 128, (P j).lo) = -2114426379056021824817014271613981887 := by
  have h : (List.ofFn fun j : Fin 128 ↦ (P j).lo).sum = -2114426379056021824817014271613981887 := by decide +kernel
  rw [List.sum_ofFn] at h
  exact (Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (P j).lo) 128).symm.trans h

private theorem sum_hi : (∑ j ∈ Finset.range 128, (P j).hi) = 122166145651259985984473298555983677770 := by
  have h : (List.ofFn fun j : Fin 128 ↦ (P j).hi).sum = 122166145651259985984473298555983677770 := by decide +kernel
  rw [List.sum_ofFn] at h
  exact (Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (P j).hi) 128).symm.trans h

theorem endpointGap_certified {b w : ℝ}
    (hb : b ∈ Icc (2211/1000) (2212/1000)) (hw : w ∈ Icc (47865/100000) (47877/100000)) :
    endpointGap w b ∈ Ioo (-(1/1000)) (17/1000) := by
  have hB : B.Holds b := holds_hull_between (holds_ratio 2211 1000 (by norm_num))
    (holds_ratio 2212 1000 (by norm_num)) hb.1 hb.2
  have hW : W.Holds w := holds_hull_between (holds_ratio 47865 100000 (by norm_num))
    (holds_ratio 47877 100000 (by norm_num)) hw.1 hw.2
  have hb' : b ∈ Icc 0 (9/4) := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have hw' : w ∈ Ioo 0 1 := ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have hw₀ : 10/21 ≤ w := by linarith [hw.1]
  have h := endpointGap_of_darboux hb' hw' hw₀ hB hW (by decide : 0 < 128) P checked
  have hlo : (∑ j ∈ Finset.range 128, (P j).lower) = (-2114426379056021824817014271613981887:ℝ)/(scale:ℝ) := by
    simp only [lower,←Finset.sum_div,←Int.cast_sum,sum_lo,Int.cast_ofNat,Int.cast_neg]
  have hhi : (∑ j ∈ Finset.range 128, (P j).upper) = (122166145651259985984473298555983677770:ℝ)/(scale:ℝ) := by
    simp only [upper,←Finset.sum_div,←Int.cast_sum,sum_hi,Int.cast_ofNat,Int.cast_neg]
  rw [hlo,hhi] at h
  refine ⟨lt_trans ?_ h.1,lt_trans h.2 ?_⟩ <;> norm_num [panelStep,scale]

#print axioms endpointGap_certified

end
end MathProofs.SequentialRobustLearning.EndpointW33
