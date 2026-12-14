import MathProofs.SequentialMiddleChunksA2353B2435W55Part00
import MathProofs.SequentialMiddleChunksA2353B2435W55Part03
import MathProofs.SequentialMiddleChunksA2353B2435W55Part06
import MathProofs.SequentialMiddleChunksA2353B2435W55Part09

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
open DyadicBox
open MiddleScalarA2353B2435W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
theorem mixed_literal_sum :
    (∑ p : MiddleCurvTimeW48, (mixedBox p).lo) = (-10021308851500486860758731976327692444:ℤ) := by
  rw [sum_mixed_panels]
  let m : Fin 11 → ℤ := ![-220908134302397537294073718863389,-6848152163374323656116285284767100,-46611616337805880369049554680192672,-172529252890172476626671574432376405,-361850202956726106573332532985258806,-606573734942575431105407884170493307,-887539465634445104358256478757322065,-1288859738659933214847937170852538663,-1688920937789480479648305836614030286,-2171045521630930175840974861355857040,-2790309320360741270195385723475992711]
  have hm : mixedPanelSum = m := by
    funext j
    fin_cases j
    · exact panel00
    · exact panel01
    · exact panel02
    · exact panel03
    · exact panel04
    · exact panel05
    · exact panel06
    · exact panel07
    · exact panel08
    · exact panel09
    · exact panel10
  rw [hm]
  decide +kernel

theorem mixed_exact_cap :
    2*H-3*MidpointOracleA2353B2435W46.Pbound/(2435/1000:ℝ)^4-(∑ p, (mixedBox p).lower)+131520/10^9 < -(527:ℝ)/10^5 := by
  unfold H MidpointOracleA2353B2435W46.Pbound lower
  rw [←Finset.sum_div,←Int.cast_sum,mixed_literal_sum]
  norm_num [leftHBox,upper,scale]

noncomputable section
theorem curvature_from_kept_chunks {a b w : ℝ}
    (ha : a ∈ Icc (2353/1000:ℝ) (2435/1000))
    (hb : b ∈ Icc (2211/1000:ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000:ℝ) (47877/100000))
    (hLeft : oracleShortBoxW39 (ratio 2353 1000) = some leftHBox)
    (hGrid : ∀ j < 15, oracleShortBoxW39 (ratio (MidpointOracleA2353B2435W46.node j) 1000) = some (MidpointOracleA2353B2435W46.HH j))
    (hKeep : ∀ p j, ¬ useCheap p j = true → KeptChunk p j) :
    integratedSaddleJet 2 a b w < -(527:ℝ)/10^5 := by
  have hw0 : w ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
  have hb0 : b ∈ Icc (0:ℝ) (2212/1000) := ⟨by linarith only [hb.1],hb.2⟩
  have Hh : oracleH (2353/1000) ≤ H :=
    exact_oracle_H_upper_w39 (holds_ratio 2353 1000 (by decide))
      (by rw [abs_of_nonneg (by norm_num)]; norm_num) hLeft
  have Hp := MidpointOracleA2353B2435W46.prefix_of_boxes hGrid
  have hA : aBox.Holds a := holds_hull_between (holds_ratio 2353 1000 (by decide))
    (holds_ratio 2435 1000 (by decide)) ha.1 ha.2
  have hB : bBox.Holds b := holds_hull_between (holds_ratio 2211 1000 (by decide))
    (holds_ratio 2212 1000 (by decide)) hb.1 hb.2
  have hW : wBox.Holds w := holds_hull_between (holds_ratio 47865 100000 (by decide))
    (holds_ratio 47877 100000 (by decide)) hw.1 hw.2
  have hbox : (∑ p : MiddleCurvTimeW48, (mixedBox p).lower) ≤ shiftFixedFirstQuadratureMiddleW48 a b w := by
    apply tensor_curvature_lower_of_mixed_rows_w51
    intro p
    apply curvature_join_chunks_w55 p (chunkBound p)
    intro j
    by_cases h : useCheap p j = true
    · rw [show chunkBound p j = curvatureAnalyticChunkBoxW55 p (chunkMass j) by simp [chunkBound,h],
        ←chunkMass_checked]
      exact curvature_chunk_analytic_lower_w55 (by norm_num) hb0 hw0
        (by linarith only [hw.2]) MiddleObsCacheN5W40.table p _
        (fun q _ ↦ curvature_middle_chunk_cache_w55 _ MiddleObsCacheN5W40.all_cached q)
    · rw [show chunkBound p j = literalChunk p j by simp [chunkBound,h]]
      obtain ⟨K,mask,hK,hD⟩ := hKeep p j h
      exact (curvature_middle_chunk_detailed_w55 hA hB hW hw0 p MiddleObsCacheN5W40.table
        (middleCurvChooseW48 mask) MiddleObsCacheN5W40.all_cached hK j hD).1
  exact (actual_curvature_upper_of_normalized_middle_w48 (by norm_num) ha (by
    rw [abs_of_nonneg (by linarith only [ha.1])]; linarith only [ha.2])
    ⟨hb0.1,by linarith only [hb.2]⟩ hw0 Hh Hp hbox).trans_lt mixed_exact_cap

#print axioms mixed_exact_cap
#print axioms curvature_from_kept_chunks
end
end MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
