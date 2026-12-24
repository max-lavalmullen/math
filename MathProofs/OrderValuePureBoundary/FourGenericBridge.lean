import MathProofs.OrderValueFourOfferCompression
import MathProofs.OrderValueHorizonPanels
namespace OrderValue
open Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem hid_literal_0 (G:Fin 4→ℝ→ℝ): hiddenStage G 1 ({0}:Finset (Fin 4))=G 0 0:=by
  rw [hiddenStage]
  rw [Finset.sum_singleton]
  rw [show ({0}:Finset (Fin 4)).card=1 by decide]
  rw [show ({0}:Finset (Fin 4)).erase 0=(∅:Finset (Fin 4)) by decide]
  norm_num [hiddenStage,avgF,pairF,hF,h4F]
  <;> ring

theorem hid_literal_1 (G:Fin 4→ℝ→ℝ): hiddenStage G 1 ({1}:Finset (Fin 4))=G 1 0:=by
  rw [hiddenStage]
  rw [Finset.sum_singleton]
  rw [show ({1}:Finset (Fin 4)).card=1 by decide]
  rw [show ({1}:Finset (Fin 4)).erase 1=(∅:Finset (Fin 4)) by decide]
  norm_num [hiddenStage,avgF,pairF,hF,h4F]
  <;> ring

theorem hid_literal_2 (G:Fin 4→ℝ→ℝ): hiddenStage G 1 ({2}:Finset (Fin 4))=G 2 0:=by
  rw [hiddenStage]
  rw [Finset.sum_singleton]
  rw [show ({2}:Finset (Fin 4)).card=1 by decide]
  rw [show ({2}:Finset (Fin 4)).erase 2=(∅:Finset (Fin 4)) by decide]
  norm_num [hiddenStage,avgF,pairF,hF,h4F]
  <;> ring

theorem hid_literal_3 (G:Fin 4→ℝ→ℝ): hiddenStage G 1 ({3}:Finset (Fin 4))=G 3 0:=by
  rw [hiddenStage]
  rw [Finset.sum_singleton]
  rw [show ({3}:Finset (Fin 4)).card=1 by decide]
  rw [show ({3}:Finset (Fin 4)).erase 3=(∅:Finset (Fin 4)) by decide]
  norm_num [hiddenStage,avgF,pairF,hF,h4F]
  <;> ring

theorem hid_literal_01 (G:Fin 4→ℝ→ℝ): hiddenStage G 2 ({0,1}:Finset (Fin 4))=avgF (G 0) (G 1):=by
  rw [hiddenStage]
  rw [Finset.sum_insert (by decide : (0:Fin 4)∉({1}:Finset (Fin 4)))]
  rw [Finset.sum_singleton]
  rw [show ({0,1}:Finset (Fin 4)).card=2 by decide]
  rw [show ({0,1}:Finset (Fin 4)).erase 0=({1}:Finset (Fin 4)) by decide]
  rw [hid_literal_1]
  rw [show ({0,1}:Finset (Fin 4)).erase 1=({0}:Finset (Fin 4)) by decide]
  rw [hid_literal_0]
  norm_num [hiddenStage,avgF,pairF,hF,h4F]
  <;> ring

theorem hid_literal_02 (G:Fin 4→ℝ→ℝ): hiddenStage G 2 ({0,2}:Finset (Fin 4))=avgF (G 0) (G 2):=by
  rw [hiddenStage]
  rw [Finset.sum_insert (by decide : (0:Fin 4)∉({2}:Finset (Fin 4)))]
  rw [Finset.sum_singleton]
  rw [show ({0,2}:Finset (Fin 4)).card=2 by decide]
  rw [show ({0,2}:Finset (Fin 4)).erase 0=({2}:Finset (Fin 4)) by decide]
  rw [hid_literal_2]
  rw [show ({0,2}:Finset (Fin 4)).erase 2=({0}:Finset (Fin 4)) by decide]
  rw [hid_literal_0]
  norm_num [hiddenStage,avgF,pairF,hF,h4F]
  <;> ring

theorem hid_literal_03 (G:Fin 4→ℝ→ℝ): hiddenStage G 2 ({0,3}:Finset (Fin 4))=avgF (G 0) (G 3):=by
  rw [hiddenStage]
  rw [Finset.sum_insert (by decide : (0:Fin 4)∉({3}:Finset (Fin 4)))]
  rw [Finset.sum_singleton]
  rw [show ({0,3}:Finset (Fin 4)).card=2 by decide]
  rw [show ({0,3}:Finset (Fin 4)).erase 0=({3}:Finset (Fin 4)) by decide]
  rw [hid_literal_3]
  rw [show ({0,3}:Finset (Fin 4)).erase 3=({0}:Finset (Fin 4)) by decide]
  rw [hid_literal_0]
  norm_num [hiddenStage,avgF,pairF,hF,h4F]
  <;> ring

theorem hid_literal_12 (G:Fin 4→ℝ→ℝ): hiddenStage G 2 ({1,2}:Finset (Fin 4))=avgF (G 1) (G 2):=by
  rw [hiddenStage]
  rw [Finset.sum_insert (by decide : (1:Fin 4)∉({2}:Finset (Fin 4)))]
  rw [Finset.sum_singleton]
  rw [show ({1,2}:Finset (Fin 4)).card=2 by decide]
  rw [show ({1,2}:Finset (Fin 4)).erase 1=({2}:Finset (Fin 4)) by decide]
  rw [hid_literal_2]
  rw [show ({1,2}:Finset (Fin 4)).erase 2=({1}:Finset (Fin 4)) by decide]
  rw [hid_literal_1]
  norm_num [hiddenStage,avgF,pairF,hF,h4F]
  <;> ring

theorem hid_literal_13 (G:Fin 4→ℝ→ℝ): hiddenStage G 2 ({1,3}:Finset (Fin 4))=avgF (G 1) (G 3):=by
  rw [hiddenStage]
  rw [Finset.sum_insert (by decide : (1:Fin 4)∉({3}:Finset (Fin 4)))]
  rw [Finset.sum_singleton]
  rw [show ({1,3}:Finset (Fin 4)).card=2 by decide]
  rw [show ({1,3}:Finset (Fin 4)).erase 1=({3}:Finset (Fin 4)) by decide]
  rw [hid_literal_3]
  rw [show ({1,3}:Finset (Fin 4)).erase 3=({1}:Finset (Fin 4)) by decide]
  rw [hid_literal_1]
  norm_num [hiddenStage,avgF,pairF,hF,h4F]
  <;> ring

theorem hid_literal_23 (G:Fin 4→ℝ→ℝ): hiddenStage G 2 ({2,3}:Finset (Fin 4))=avgF (G 2) (G 3):=by
  rw [hiddenStage]
  rw [Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4)))]
  rw [Finset.sum_singleton]
  rw [show ({2,3}:Finset (Fin 4)).card=2 by decide]
  rw [show ({2,3}:Finset (Fin 4)).erase 2=({3}:Finset (Fin 4)) by decide]
  rw [hid_literal_3]
  rw [show ({2,3}:Finset (Fin 4)).erase 3=({2}:Finset (Fin 4)) by decide]
  rw [hid_literal_2]
  norm_num [hiddenStage,avgF,pairF,hF,h4F]
  <;> ring

theorem hid_literal_012 (G:Fin 4→ℝ→ℝ): hiddenStage G 3 ({0,1,2}:Finset (Fin 4))=hF (G 0) (G 1) (G 2):=by
  rw [hiddenStage]
  rw [Finset.sum_insert (by decide : (0:Fin 4)∉({1,2}:Finset (Fin 4)))]
  rw [Finset.sum_insert (by decide : (1:Fin 4)∉({2}:Finset (Fin 4)))]
  rw [Finset.sum_singleton]
  rw [show ({0,1,2}:Finset (Fin 4)).card=3 by decide]
  rw [show ({0,1,2}:Finset (Fin 4)).erase 0=({1,2}:Finset (Fin 4)) by decide]
  rw [hid_literal_12]
  rw [show ({0,1,2}:Finset (Fin 4)).erase 1=({0,2}:Finset (Fin 4)) by decide]
  rw [hid_literal_02]
  rw [show ({0,1,2}:Finset (Fin 4)).erase 2=({0,1}:Finset (Fin 4)) by decide]
  rw [hid_literal_01]
  norm_num [hiddenStage,avgF,pairF,hF,h4F]
  <;> ring

theorem hid_literal_013 (G:Fin 4→ℝ→ℝ): hiddenStage G 3 ({0,1,3}:Finset (Fin 4))=hF (G 0) (G 1) (G 3):=by
  rw [hiddenStage]
  rw [Finset.sum_insert (by decide : (0:Fin 4)∉({1,3}:Finset (Fin 4)))]
  rw [Finset.sum_insert (by decide : (1:Fin 4)∉({3}:Finset (Fin 4)))]
  rw [Finset.sum_singleton]
  rw [show ({0,1,3}:Finset (Fin 4)).card=3 by decide]
  rw [show ({0,1,3}:Finset (Fin 4)).erase 0=({1,3}:Finset (Fin 4)) by decide]
  rw [hid_literal_13]
  rw [show ({0,1,3}:Finset (Fin 4)).erase 1=({0,3}:Finset (Fin 4)) by decide]
  rw [hid_literal_03]
  rw [show ({0,1,3}:Finset (Fin 4)).erase 3=({0,1}:Finset (Fin 4)) by decide]
  rw [hid_literal_01]
  norm_num [hiddenStage,avgF,pairF,hF,h4F]
  <;> ring

theorem hid_literal_023 (G:Fin 4→ℝ→ℝ): hiddenStage G 3 ({0,2,3}:Finset (Fin 4))=hF (G 0) (G 2) (G 3):=by
  rw [hiddenStage]
  rw [Finset.sum_insert (by decide : (0:Fin 4)∉({2,3}:Finset (Fin 4)))]
  rw [Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4)))]
  rw [Finset.sum_singleton]
  rw [show ({0,2,3}:Finset (Fin 4)).card=3 by decide]
  rw [show ({0,2,3}:Finset (Fin 4)).erase 0=({2,3}:Finset (Fin 4)) by decide]
  rw [hid_literal_23]
  rw [show ({0,2,3}:Finset (Fin 4)).erase 2=({0,3}:Finset (Fin 4)) by decide]
  rw [hid_literal_03]
  rw [show ({0,2,3}:Finset (Fin 4)).erase 3=({0,2}:Finset (Fin 4)) by decide]
  rw [hid_literal_02]
  norm_num [hiddenStage,avgF,pairF,hF,h4F]
  <;> ring

theorem hid_literal_123 (G:Fin 4→ℝ→ℝ): hiddenStage G 3 ({1,2,3}:Finset (Fin 4))=hF (G 1) (G 2) (G 3):=by
  rw [hiddenStage]
  rw [Finset.sum_insert (by decide : (1:Fin 4)∉({2,3}:Finset (Fin 4)))]
  rw [Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4)))]
  rw [Finset.sum_singleton]
  rw [show ({1,2,3}:Finset (Fin 4)).card=3 by decide]
  rw [show ({1,2,3}:Finset (Fin 4)).erase 1=({2,3}:Finset (Fin 4)) by decide]
  rw [hid_literal_23]
  rw [show ({1,2,3}:Finset (Fin 4)).erase 2=({1,3}:Finset (Fin 4)) by decide]
  rw [hid_literal_13]
  rw [show ({1,2,3}:Finset (Fin 4)).erase 3=({1,2}:Finset (Fin 4)) by decide]
  rw [hid_literal_12]
  norm_num [hiddenStage,avgF,pairF,hF,h4F]
  <;> ring

theorem hid_literal_0123 (G:Fin 4→ℝ→ℝ): hiddenStage G 4 ({0,1,2,3}:Finset (Fin 4))=h4F (G 0) (G 1) (G 2) (G 3):=by
  rw [hiddenStage]
  rw [Finset.sum_insert (by decide : (0:Fin 4)∉({1,2,3}:Finset (Fin 4)))]
  rw [Finset.sum_insert (by decide : (1:Fin 4)∉({2,3}:Finset (Fin 4)))]
  rw [Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4)))]
  rw [Finset.sum_singleton]
  rw [show ({0,1,2,3}:Finset (Fin 4)).card=4 by decide]
  rw [show ({0,1,2,3}:Finset (Fin 4)).erase 0=({1,2,3}:Finset (Fin 4)) by decide]
  rw [hid_literal_123]
  rw [show ({0,1,2,3}:Finset (Fin 4)).erase 1=({0,2,3}:Finset (Fin 4)) by decide]
  rw [hid_literal_023]
  rw [show ({0,1,2,3}:Finset (Fin 4)).erase 2=({0,1,3}:Finset (Fin 4)) by decide]
  rw [hid_literal_013]
  rw [show ({0,1,2,3}:Finset (Fin 4)).erase 3=({0,1,2}:Finset (Fin 4)) by decide]
  rw [hid_literal_012]
  norm_num [hiddenStage,avgF,pairF,hF,h4F]
  <;> ring

theorem four_hidden_bridge (G:Fin 4→ℝ→ℝ):
    hiddenOrder G=h4F (G 0) (G 1) (G 2) (G 3):=by
  unfold hiddenOrder
  rw [show (univ:Finset (Fin 4))={0,1,2,3} by decide]
  exact hid_literal_0123 G

theorem four_revealed_bridge (G:Fin 4→ℝ→ℝ):
    revealedOrder G=r4F (G 0) (G 1) (G 2) (G 3):=by
  let L:List (Fin 4):=[0,1,2,3]
  have P:(univ:Finset (Fin 4)).toList.Perm L:=by
    apply List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _) (by decide)
    rw [Finset.toList_toFinset]
    decide
  unfold revealedOrder
  rw [show (((univ:Finset (Fin 4)).toList.permutations).map (revealedStage G)).sum=
    (L.permutations.map (revealedStage G)).sum from ((P.permutations).map _).sum_eq]
  let Q:List (List (Fin 4)):=[[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],[1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],[2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]
  have T:L.permutations.Perm Q:=by
    apply (List.permutations_perm_permutations' L).trans
    dsimp [L,Q]
    simp only [List.permutations',List.permutations'Aux,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_cons,List.nil_append]
    decide
  rw [show (L.permutations.map (revealedStage G)).sum=(Q.map (revealedStage G)).sum from (T.map _).sum_eq]
  norm_num [Q,revealedStage,r4F,pairF,Nat.factorial]
  <;> ring

#print axioms four_hidden_bridge
#print axioms four_revealed_bridge
end
end OrderValue
