import MathProofs.SequentialLateChunksA2689B2700W55Part00
import MathProofs.SequentialLateChunksA2689B2700W55Part03
import MathProofs.SequentialLateChunksA2689B2700W55Part06
import MathProofs.SequentialLateChunksA2689B2700W55Part09

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open DyadicBox
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
theorem mixed_literal_sum :
    (∑ p : LateCurvTimeW48, (mixedBox p).lo) = (-8342424867158927704247284528958643217:ℤ) := by
  rw [sum_mixed_panels]
  let m : Fin 12 → ℤ := ![-143025343311000344136954504071404,-3752322388575960328791341911507497,-14202881149052711646043625509901789,-56878246802243629597039297946321042,-155580073357646309491398866603494162,-323457803690342011877356287345577606,-550732526498163454953183408403757399,-817842454335632809562418476852029018,-1110355194532879325639027409942066091,-1425169249674653684552986019246372527,-1763978768521944058462815236216130773,-2120332320864482747792087604477413909]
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
    · exact panel11
  rw [hm]
  decide +kernel

theorem mixed_exact_cap :
    2*H-3*MidpointOracleA2689B2700W46.Pbound/(2700/1000:ℝ)^4-(∑ p, (mixedBox p).lower)+4380/10^9 < -(527:ℝ)/10^5 := by
  unfold H MidpointOracleA2689B2700W46.Pbound lower
  rw [←Finset.sum_div,←Int.cast_sum,mixed_literal_sum]
  norm_num [leftHBox,upper,scale]

noncomputable section
theorem curvature_from_kept_chunks {a b w : ℝ}
    (ha : a ∈ Icc (2689/1000:ℝ) (2700/1000))
    (hb : b ∈ Icc (2211/1000:ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000:ℝ) (47877/100000))
    (hLeft : oracleShortBoxW39 (ratio 2689 1000) = some leftHBox)
    (hGrid : ∀ j < 16, oracleShortBoxW39 (ratio (MidpointOracleA2689B2700W46.node j) 1000) = some (MidpointOracleA2689B2700W46.HH j))
    (hKeep : ∀ p j, ¬ useCheap p j = true → KeptChunk p j) :
    integratedSaddleJet 2 a b w < -(527:ℝ)/10^5 := by
  have hw0 : w ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
  have hb0 : b ∈ Icc (0:ℝ) (2212/1000) := ⟨by linarith only [hb.1],hb.2⟩
  have Hh : oracleH (2689/1000) ≤ H :=
    exact_oracle_H_upper_w39 (holds_ratio 2689 1000 (by decide))
      (by rw [abs_of_nonneg (by norm_num)]; norm_num) hLeft
  have Hp := MidpointOracleA2689B2700W46.prefix_of_boxes hGrid
  have hA : aBox.Holds a := holds_hull_between (holds_ratio 2689 1000 (by decide))
    (holds_ratio 2700 1000 (by decide)) ha.1 ha.2
  have hB : bBox.Holds b := holds_hull_between (holds_ratio 2211 1000 (by decide))
    (holds_ratio 2212 1000 (by decide)) hb.1 hb.2
  have hW : wBox.Holds w := holds_hull_between (holds_ratio 47865 100000 (by decide))
    (holds_ratio 47877 100000 (by decide)) hw.1 hw.2
  have hbox : (∑ p : LateCurvTimeW48, (mixedBox p).lower) ≤ shiftFixedFirstQuadratureLateW48 a b w := by
    apply tensor_curvature_lower_of_mixed_rows_w51
    intro p
    apply curvature_join_chunks_w55 p (chunkBound p)
    intro j
    by_cases h : useCheap p j = true
    · rw [show chunkBound p j = curvatureAnalyticChunkBoxW55 p (chunkMass j) by simp [chunkBound,h],
        ←chunkMass_checked]
      exact curvature_chunk_analytic_lower_w55 (by norm_num) hb0 hw0
        (by linarith only [hw.2]) LateObsCacheN6W40.table p _
        (fun q _ ↦ curvature_late_chunk_cache_w55 _ LateObsCacheN6W40.all_cached q)
    · rw [show chunkBound p j = literalChunk p j by simp [chunkBound,h]]
      obtain ⟨K,mask,hK,hD⟩ := hKeep p j h
      exact (curvature_late_chunk_detailed_w55 hA hB hW hw0 p LateObsCacheN6W40.table
        (lateCurvChooseW48 mask) LateObsCacheN6W40.all_cached hK j hD).1
  exact (actual_curvature_upper_of_normalized_late_w48 (by norm_num) ha (by
    rw [abs_of_nonneg (by linarith only [ha.1])]; linarith only [ha.2])
    ⟨hb0.1,by linarith only [hb.2]⟩ hw0 Hh Hp hbox).trans_lt mixed_exact_cap

#print axioms mixed_exact_cap
#print axioms curvature_from_kept_chunks
end
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
