import MathProofs.SequentialCurvatureChunkShortcutW55
import MathProofs.SequentialLateCurvatureReplayW48
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
noncomputable section
theorem curvature_late_chunk_cache_w55 (C : LateCurvObsW48 → ShiftObsCachedW40)
    (hC : ∀ q, lateObsCachedAtW48 6 q = some (C q)) (q : LateCurvObsW48) :
    (curvatureObsBoxW51 (C q)).Holds
      (compositeWeight 0 5 6 q * (compositeNode 0 5 6 q * phi (compositeNode 0 5 6 q))) := by
  obtain ⟨hz,hw,hg⟩ := lateObsCachedAt_parts_w48 (hC q)
  have hZ : (C q).z.Holds (compositeNode 0 5 6 q) := by
    rw [hz]
    simpa [quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 5 6 q)
  have hW : (C q).weight.Holds (compositeWeight 0 5 6 q) := by
    rw [hw]
    simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 5 6 q)
  exact holds_mul hW (holds_mul hZ (fastPhi_sound fineExp_sound_w38 hZ hg))

theorem curvature_late_chunk_detailed_w55 {A B W K D : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (p : LateCurvTimeW48) (C : LateCurvObsW48 → ShiftObsCachedW40) (choose : LateCurvObsW48 → Bool)
    (hC : ∀ q, lateObsCachedAtW48 6 q = some (C q))
    (hk : lateCurvCoeffW48 B W p = some K) (j : Fin 6)
    (h : lateCurvHybridChunkW48 B W K (fixedAffineDataW43 A B (lateCurvTimeBoxW48 p))
      C choose j = some D) :
    D.Holds (((curvatureChunkObsPanelW55 j).map fun q ↦ compositeWeight 0 5 6 q *
      shiftedFixedStateFirstW39 a b w (compositeNode 0 1 12 p) (compositeNode 0 5 6 q)).sum) := by
  have hu : (lateCurvTimeBoxW48 p).Holds (compositeNode 0 1 12 p) := by
    simpa [lateCurvTimeBoxW48,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 12 p)
  exact sumBoxes_sound _ _ _ (fun q _ Z hz ↦
    lateCurvHybrid_node_sound_w48 ha hb hw hw0 hu hk q (C q) (hC q) (choose q) hz) h

#print axioms curvature_late_chunk_cache_w55
#print axioms curvature_late_chunk_detailed_w55
end
end MathProofs.SequentialRobustLearning
