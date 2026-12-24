import MathProofs.OrderValueActiveCounts.ActiveSubset
import MathProofs.OrderValueActiveCounts.SortedRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Sharp active-cardinality certificate on descending labeled sure payoffs. -/
theorem exact_active_4_sorted {F:ℝ→ℝ}{c:Fin 4→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 4)),(c i:ℝ)≤B)
    (act:∀ i:Fin 4, B≤F (c i))(sorted:Antitone c):
    198*M.RB univ≤205*M.HB univ:=by
  have v0:=subsetV_empty M muB
  have d0:=subsetD_empty M muB
  have e0:=subsetE_empty M muB
  have top1:top c ({0}:Finset (Fin 4))=(c 0:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤0)
    · exact le_top c (by decide)
  have vr1:=subsetV_rec M ({0}:Finset (Fin 4)) (subset_univ _) (by decide) (by rw [top1]; exact act 0)
  rw [top1] at vr1
  rw [show ({0}:Finset (Fin 4)).card=1 by decide,Finset.sum_singleton,show ({0}:Finset (Fin 4)).erase 0=(∅:Finset (Fin 4)) by decide] at vr1
  norm_num at vr1
  have v1:subsetV M ({0}:Finset (Fin 4))=(surplus F B (c 0)):=by
    unfold surplus at *
    linarith only [vr1,v0]
  have dr1:=subsetD_rec M hF bounds ({0}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({0}:Finset (Fin 4)).card=1 by decide,Finset.sum_singleton,show ({0}:Finset (Fin 4)).erase 0=(∅:Finset (Fin 4)) by decide] at dr1
  norm_num at dr1
  have d1:subsetD M ({0}:Finset (Fin 4))=(subsetG M ({0}:Finset (Fin 4))):=by
    linarith only [dr1,d0]
  have er1:=subsetE_rec M ({0}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({0}:Finset (Fin 4)).card=1 by decide,Finset.sum_singleton,show ({0}:Finset (Fin 4)).erase 0=(∅:Finset (Fin 4)) by decide] at er1
  norm_num at er1
  have e1:subsetE M ({0}:Finset (Fin 4))=(surplus F B (c 0)):=by
    linarith only [er1,v1,e0]
  have top2:top c ({1}:Finset (Fin 4))=(c 1:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl
      · exact_mod_cast sorted (by decide : (1:Fin 4)≤1)
    · exact le_top c (by decide)
  have vr2:=subsetV_rec M ({1}:Finset (Fin 4)) (subset_univ _) (by decide) (by rw [top2]; exact act 1)
  rw [top2] at vr2
  rw [show ({1}:Finset (Fin 4)).card=1 by decide,Finset.sum_singleton,show ({1}:Finset (Fin 4)).erase 1=(∅:Finset (Fin 4)) by decide] at vr2
  norm_num at vr2
  have v2:subsetV M ({1}:Finset (Fin 4))=(surplus F B (c 1)):=by
    unfold surplus at *
    linarith only [vr2,v0]
  have dr2:=subsetD_rec M hF bounds ({1}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({1}:Finset (Fin 4)).card=1 by decide,Finset.sum_singleton,show ({1}:Finset (Fin 4)).erase 1=(∅:Finset (Fin 4)) by decide] at dr2
  norm_num at dr2
  have d2:subsetD M ({1}:Finset (Fin 4))=(subsetG M ({1}:Finset (Fin 4))):=by
    linarith only [dr2,d0]
  have er2:=subsetE_rec M ({1}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({1}:Finset (Fin 4)).card=1 by decide,Finset.sum_singleton,show ({1}:Finset (Fin 4)).erase 1=(∅:Finset (Fin 4)) by decide] at er2
  norm_num at er2
  have e2:subsetE M ({1}:Finset (Fin 4))=(surplus F B (c 1)):=by
    linarith only [er2,v2,e0]
  have top3:top c ({0,1}:Finset (Fin 4))=(c 0:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤0)
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤1)
    · exact le_top c (by decide)
  have vr3:=subsetV_rec M ({0,1}:Finset (Fin 4)) (subset_univ _) (by decide) (by rw [top3]; exact act 0)
  rw [top3] at vr3
  rw [show ({0,1}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({1}:Finset (Fin 4))),Finset.sum_singleton,show ({0,1}:Finset (Fin 4)).erase 0=({1}:Finset (Fin 4)) by decide,show ({0,1}:Finset (Fin 4)).erase 1=({0}:Finset (Fin 4)) by decide] at vr3
  norm_num at vr3
  have v3:subsetV M ({0,1}:Finset (Fin 4))=(3/2:ℝ)*(surplus F B (c 0)) + (1/2:ℝ)*(surplus F B (c 1)):=by
    unfold surplus at *
    linarith only [vr3,v2,v1]
  have dr3:=subsetD_rec M hF bounds ({0,1}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({0,1}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({1}:Finset (Fin 4))),Finset.sum_singleton,show ({0,1}:Finset (Fin 4)).erase 0=({1}:Finset (Fin 4)) by decide,show ({0,1}:Finset (Fin 4)).erase 1=({0}:Finset (Fin 4)) by decide] at dr3
  norm_num at dr3
  have d3:subsetD M ({0,1}:Finset (Fin 4))=(1/2:ℝ)*(subsetG M ({0}:Finset (Fin 4))) + (1/2:ℝ)*(subsetG M ({1}:Finset (Fin 4))) + (subsetG M ({0,1}:Finset (Fin 4))):=by
    linarith only [dr3,d2,d1]
  have er3:=subsetE_rec M ({0,1}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({0,1}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({1}:Finset (Fin 4))),Finset.sum_singleton,show ({0,1}:Finset (Fin 4)).erase 0=({1}:Finset (Fin 4)) by decide,show ({0,1}:Finset (Fin 4)).erase 1=({0}:Finset (Fin 4)) by decide] at er3
  norm_num at er3
  have e3:subsetE M ({0,1}:Finset (Fin 4))=2*(surplus F B (c 0)) + (surplus F B (c 1)):=by
    linarith only [er3,v3,e2,e1]
  have top4:top c ({2}:Finset (Fin 4))=(c 2:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl
      · exact_mod_cast sorted (by decide : (2:Fin 4)≤2)
    · exact le_top c (by decide)
  have vr4:=subsetV_rec M ({2}:Finset (Fin 4)) (subset_univ _) (by decide) (by rw [top4]; exact act 2)
  rw [top4] at vr4
  rw [show ({2}:Finset (Fin 4)).card=1 by decide,Finset.sum_singleton,show ({2}:Finset (Fin 4)).erase 2=(∅:Finset (Fin 4)) by decide] at vr4
  norm_num at vr4
  have v4:subsetV M ({2}:Finset (Fin 4))=(surplus F B (c 2)):=by
    unfold surplus at *
    linarith only [vr4,v0]
  have dr4:=subsetD_rec M hF bounds ({2}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({2}:Finset (Fin 4)).card=1 by decide,Finset.sum_singleton,show ({2}:Finset (Fin 4)).erase 2=(∅:Finset (Fin 4)) by decide] at dr4
  norm_num at dr4
  have d4:subsetD M ({2}:Finset (Fin 4))=(subsetG M ({2}:Finset (Fin 4))):=by
    linarith only [dr4,d0]
  have er4:=subsetE_rec M ({2}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({2}:Finset (Fin 4)).card=1 by decide,Finset.sum_singleton,show ({2}:Finset (Fin 4)).erase 2=(∅:Finset (Fin 4)) by decide] at er4
  norm_num at er4
  have e4:subsetE M ({2}:Finset (Fin 4))=(surplus F B (c 2)):=by
    linarith only [er4,v4,e0]
  have top5:top c ({0,2}:Finset (Fin 4))=(c 0:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤0)
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤2)
    · exact le_top c (by decide)
  have vr5:=subsetV_rec M ({0,2}:Finset (Fin 4)) (subset_univ _) (by decide) (by rw [top5]; exact act 0)
  rw [top5] at vr5
  rw [show ({0,2}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({2}:Finset (Fin 4))),Finset.sum_singleton,show ({0,2}:Finset (Fin 4)).erase 0=({2}:Finset (Fin 4)) by decide,show ({0,2}:Finset (Fin 4)).erase 2=({0}:Finset (Fin 4)) by decide] at vr5
  norm_num at vr5
  have v5:subsetV M ({0,2}:Finset (Fin 4))=(3/2:ℝ)*(surplus F B (c 0)) + (1/2:ℝ)*(surplus F B (c 2)):=by
    unfold surplus at *
    linarith only [vr5,v4,v1]
  have dr5:=subsetD_rec M hF bounds ({0,2}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({0,2}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({2}:Finset (Fin 4))),Finset.sum_singleton,show ({0,2}:Finset (Fin 4)).erase 0=({2}:Finset (Fin 4)) by decide,show ({0,2}:Finset (Fin 4)).erase 2=({0}:Finset (Fin 4)) by decide] at dr5
  norm_num at dr5
  have d5:subsetD M ({0,2}:Finset (Fin 4))=(1/2:ℝ)*(subsetG M ({0}:Finset (Fin 4))) + (1/2:ℝ)*(subsetG M ({2}:Finset (Fin 4))) + (subsetG M ({0,2}:Finset (Fin 4))):=by
    linarith only [dr5,d4,d1]
  have er5:=subsetE_rec M ({0,2}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({0,2}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({2}:Finset (Fin 4))),Finset.sum_singleton,show ({0,2}:Finset (Fin 4)).erase 0=({2}:Finset (Fin 4)) by decide,show ({0,2}:Finset (Fin 4)).erase 2=({0}:Finset (Fin 4)) by decide] at er5
  norm_num at er5
  have e5:subsetE M ({0,2}:Finset (Fin 4))=2*(surplus F B (c 0)) + (surplus F B (c 2)):=by
    linarith only [er5,v5,e4,e1]
  have top6:top c ({1,2}:Finset (Fin 4))=(c 1:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact_mod_cast sorted (by decide : (1:Fin 4)≤1)
      · exact_mod_cast sorted (by decide : (1:Fin 4)≤2)
    · exact le_top c (by decide)
  have vr6:=subsetV_rec M ({1,2}:Finset (Fin 4)) (subset_univ _) (by decide) (by rw [top6]; exact act 1)
  rw [top6] at vr6
  rw [show ({1,2}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (1:Fin 4)∉({2}:Finset (Fin 4))),Finset.sum_singleton,show ({1,2}:Finset (Fin 4)).erase 1=({2}:Finset (Fin 4)) by decide,show ({1,2}:Finset (Fin 4)).erase 2=({1}:Finset (Fin 4)) by decide] at vr6
  norm_num at vr6
  have v6:subsetV M ({1,2}:Finset (Fin 4))=(3/2:ℝ)*(surplus F B (c 1)) + (1/2:ℝ)*(surplus F B (c 2)):=by
    unfold surplus at *
    linarith only [vr6,v4,v2]
  have dr6:=subsetD_rec M hF bounds ({1,2}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({1,2}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (1:Fin 4)∉({2}:Finset (Fin 4))),Finset.sum_singleton,show ({1,2}:Finset (Fin 4)).erase 1=({2}:Finset (Fin 4)) by decide,show ({1,2}:Finset (Fin 4)).erase 2=({1}:Finset (Fin 4)) by decide] at dr6
  norm_num at dr6
  have d6:subsetD M ({1,2}:Finset (Fin 4))=(1/2:ℝ)*(subsetG M ({1}:Finset (Fin 4))) + (1/2:ℝ)*(subsetG M ({2}:Finset (Fin 4))) + (subsetG M ({1,2}:Finset (Fin 4))):=by
    linarith only [dr6,d4,d2]
  have er6:=subsetE_rec M ({1,2}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({1,2}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (1:Fin 4)∉({2}:Finset (Fin 4))),Finset.sum_singleton,show ({1,2}:Finset (Fin 4)).erase 1=({2}:Finset (Fin 4)) by decide,show ({1,2}:Finset (Fin 4)).erase 2=({1}:Finset (Fin 4)) by decide] at er6
  norm_num at er6
  have e6:subsetE M ({1,2}:Finset (Fin 4))=2*(surplus F B (c 1)) + (surplus F B (c 2)):=by
    linarith only [er6,v6,e4,e2]
  have top7:top c ({0,1,2}:Finset (Fin 4))=(c 0:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤0)
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤1)
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤2)
    · exact le_top c (by decide)
  have vr7:=subsetV_rec M ({0,1,2}:Finset (Fin 4)) (subset_univ _) (by decide) (by rw [top7]; exact act 0)
  rw [top7] at vr7
  rw [show ({0,1,2}:Finset (Fin 4)).card=3 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({1,2}:Finset (Fin 4))),Finset.sum_insert (by decide : (1:Fin 4)∉({2}:Finset (Fin 4))),Finset.sum_singleton,show ({0,1,2}:Finset (Fin 4)).erase 0=({1,2}:Finset (Fin 4)) by decide,show ({0,1,2}:Finset (Fin 4)).erase 1=({0,2}:Finset (Fin 4)) by decide,show ({0,1,2}:Finset (Fin 4)).erase 2=({0,1}:Finset (Fin 4)) by decide] at vr7
  norm_num at vr7
  have v7:subsetV M ({0,1,2}:Finset (Fin 4))=2*(surplus F B (c 0)) + (2/3:ℝ)*(surplus F B (c 1)) + (1/3:ℝ)*(surplus F B (c 2)):=by
    unfold surplus at *
    linarith only [vr7,v6,v5,v3]
  have dr7:=subsetD_rec M hF bounds ({0,1,2}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({0,1,2}:Finset (Fin 4)).card=3 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({1,2}:Finset (Fin 4))),Finset.sum_insert (by decide : (1:Fin 4)∉({2}:Finset (Fin 4))),Finset.sum_singleton,show ({0,1,2}:Finset (Fin 4)).erase 0=({1,2}:Finset (Fin 4)) by decide,show ({0,1,2}:Finset (Fin 4)).erase 1=({0,2}:Finset (Fin 4)) by decide,show ({0,1,2}:Finset (Fin 4)).erase 2=({0,1}:Finset (Fin 4)) by decide] at dr7
  norm_num at dr7
  have d7:subsetD M ({0,1,2}:Finset (Fin 4))=(1/3:ℝ)*(subsetG M ({0}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({1}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({0,1}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({2}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({0,2}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({1,2}:Finset (Fin 4))) + (subsetG M ({0,1,2}:Finset (Fin 4))):=by
    linarith only [dr7,d6,d5,d3]
  have er7:=subsetE_rec M ({0,1,2}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({0,1,2}:Finset (Fin 4)).card=3 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({1,2}:Finset (Fin 4))),Finset.sum_insert (by decide : (1:Fin 4)∉({2}:Finset (Fin 4))),Finset.sum_singleton,show ({0,1,2}:Finset (Fin 4)).erase 0=({1,2}:Finset (Fin 4)) by decide,show ({0,1,2}:Finset (Fin 4)).erase 1=({0,2}:Finset (Fin 4)) by decide,show ({0,1,2}:Finset (Fin 4)).erase 2=({0,1}:Finset (Fin 4)) by decide] at er7
  norm_num at er7
  have e7:subsetE M ({0,1,2}:Finset (Fin 4))=(10/3:ℝ)*(surplus F B (c 0)) + (5/3:ℝ)*(surplus F B (c 1)) + (surplus F B (c 2)):=by
    linarith only [er7,v7,e6,e5,e3]
  have top8:top c ({3}:Finset (Fin 4))=(c 3:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl
      · exact_mod_cast sorted (by decide : (3:Fin 4)≤3)
    · exact le_top c (by decide)
  have vr8:=subsetV_rec M ({3}:Finset (Fin 4)) (subset_univ _) (by decide) (by rw [top8]; exact act 3)
  rw [top8] at vr8
  rw [show ({3}:Finset (Fin 4)).card=1 by decide,Finset.sum_singleton,show ({3}:Finset (Fin 4)).erase 3=(∅:Finset (Fin 4)) by decide] at vr8
  norm_num at vr8
  have v8:subsetV M ({3}:Finset (Fin 4))=(surplus F B (c 3)):=by
    unfold surplus at *
    linarith only [vr8,v0]
  have dr8:=subsetD_rec M hF bounds ({3}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({3}:Finset (Fin 4)).card=1 by decide,Finset.sum_singleton,show ({3}:Finset (Fin 4)).erase 3=(∅:Finset (Fin 4)) by decide] at dr8
  norm_num at dr8
  have d8:subsetD M ({3}:Finset (Fin 4))=(subsetG M ({3}:Finset (Fin 4))):=by
    linarith only [dr8,d0]
  have er8:=subsetE_rec M ({3}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({3}:Finset (Fin 4)).card=1 by decide,Finset.sum_singleton,show ({3}:Finset (Fin 4)).erase 3=(∅:Finset (Fin 4)) by decide] at er8
  norm_num at er8
  have e8:subsetE M ({3}:Finset (Fin 4))=(surplus F B (c 3)):=by
    linarith only [er8,v8,e0]
  have top9:top c ({0,3}:Finset (Fin 4))=(c 0:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤0)
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤3)
    · exact le_top c (by decide)
  have vr9:=subsetV_rec M ({0,3}:Finset (Fin 4)) (subset_univ _) (by decide) (by rw [top9]; exact act 0)
  rw [top9] at vr9
  rw [show ({0,3}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({0,3}:Finset (Fin 4)).erase 0=({3}:Finset (Fin 4)) by decide,show ({0,3}:Finset (Fin 4)).erase 3=({0}:Finset (Fin 4)) by decide] at vr9
  norm_num at vr9
  have v9:subsetV M ({0,3}:Finset (Fin 4))=(3/2:ℝ)*(surplus F B (c 0)) + (1/2:ℝ)*(surplus F B (c 3)):=by
    unfold surplus at *
    linarith only [vr9,v8,v1]
  have dr9:=subsetD_rec M hF bounds ({0,3}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({0,3}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({0,3}:Finset (Fin 4)).erase 0=({3}:Finset (Fin 4)) by decide,show ({0,3}:Finset (Fin 4)).erase 3=({0}:Finset (Fin 4)) by decide] at dr9
  norm_num at dr9
  have d9:subsetD M ({0,3}:Finset (Fin 4))=(1/2:ℝ)*(subsetG M ({0}:Finset (Fin 4))) + (1/2:ℝ)*(subsetG M ({3}:Finset (Fin 4))) + (subsetG M ({0,3}:Finset (Fin 4))):=by
    linarith only [dr9,d8,d1]
  have er9:=subsetE_rec M ({0,3}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({0,3}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({0,3}:Finset (Fin 4)).erase 0=({3}:Finset (Fin 4)) by decide,show ({0,3}:Finset (Fin 4)).erase 3=({0}:Finset (Fin 4)) by decide] at er9
  norm_num at er9
  have e9:subsetE M ({0,3}:Finset (Fin 4))=2*(surplus F B (c 0)) + (surplus F B (c 3)):=by
    linarith only [er9,v9,e8,e1]
  have top10:top c ({1,3}:Finset (Fin 4))=(c 1:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact_mod_cast sorted (by decide : (1:Fin 4)≤1)
      · exact_mod_cast sorted (by decide : (1:Fin 4)≤3)
    · exact le_top c (by decide)
  have vr10:=subsetV_rec M ({1,3}:Finset (Fin 4)) (subset_univ _) (by decide) (by rw [top10]; exact act 1)
  rw [top10] at vr10
  rw [show ({1,3}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (1:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({1,3}:Finset (Fin 4)).erase 1=({3}:Finset (Fin 4)) by decide,show ({1,3}:Finset (Fin 4)).erase 3=({1}:Finset (Fin 4)) by decide] at vr10
  norm_num at vr10
  have v10:subsetV M ({1,3}:Finset (Fin 4))=(3/2:ℝ)*(surplus F B (c 1)) + (1/2:ℝ)*(surplus F B (c 3)):=by
    unfold surplus at *
    linarith only [vr10,v8,v2]
  have dr10:=subsetD_rec M hF bounds ({1,3}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({1,3}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (1:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({1,3}:Finset (Fin 4)).erase 1=({3}:Finset (Fin 4)) by decide,show ({1,3}:Finset (Fin 4)).erase 3=({1}:Finset (Fin 4)) by decide] at dr10
  norm_num at dr10
  have d10:subsetD M ({1,3}:Finset (Fin 4))=(1/2:ℝ)*(subsetG M ({1}:Finset (Fin 4))) + (1/2:ℝ)*(subsetG M ({3}:Finset (Fin 4))) + (subsetG M ({1,3}:Finset (Fin 4))):=by
    linarith only [dr10,d8,d2]
  have er10:=subsetE_rec M ({1,3}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({1,3}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (1:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({1,3}:Finset (Fin 4)).erase 1=({3}:Finset (Fin 4)) by decide,show ({1,3}:Finset (Fin 4)).erase 3=({1}:Finset (Fin 4)) by decide] at er10
  norm_num at er10
  have e10:subsetE M ({1,3}:Finset (Fin 4))=2*(surplus F B (c 1)) + (surplus F B (c 3)):=by
    linarith only [er10,v10,e8,e2]
  have top11:top c ({0,1,3}:Finset (Fin 4))=(c 0:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤0)
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤1)
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤3)
    · exact le_top c (by decide)
  have vr11:=subsetV_rec M ({0,1,3}:Finset (Fin 4)) (subset_univ _) (by decide) (by rw [top11]; exact act 0)
  rw [top11] at vr11
  rw [show ({0,1,3}:Finset (Fin 4)).card=3 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({1,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (1:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({0,1,3}:Finset (Fin 4)).erase 0=({1,3}:Finset (Fin 4)) by decide,show ({0,1,3}:Finset (Fin 4)).erase 1=({0,3}:Finset (Fin 4)) by decide,show ({0,1,3}:Finset (Fin 4)).erase 3=({0,1}:Finset (Fin 4)) by decide] at vr11
  norm_num at vr11
  have v11:subsetV M ({0,1,3}:Finset (Fin 4))=2*(surplus F B (c 0)) + (2/3:ℝ)*(surplus F B (c 1)) + (1/3:ℝ)*(surplus F B (c 3)):=by
    unfold surplus at *
    linarith only [vr11,v10,v9,v3]
  have dr11:=subsetD_rec M hF bounds ({0,1,3}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({0,1,3}:Finset (Fin 4)).card=3 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({1,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (1:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({0,1,3}:Finset (Fin 4)).erase 0=({1,3}:Finset (Fin 4)) by decide,show ({0,1,3}:Finset (Fin 4)).erase 1=({0,3}:Finset (Fin 4)) by decide,show ({0,1,3}:Finset (Fin 4)).erase 3=({0,1}:Finset (Fin 4)) by decide] at dr11
  norm_num at dr11
  have d11:subsetD M ({0,1,3}:Finset (Fin 4))=(1/3:ℝ)*(subsetG M ({0}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({1}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({0,1}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({3}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({0,3}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({1,3}:Finset (Fin 4))) + (subsetG M ({0,1,3}:Finset (Fin 4))):=by
    linarith only [dr11,d10,d9,d3]
  have er11:=subsetE_rec M ({0,1,3}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({0,1,3}:Finset (Fin 4)).card=3 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({1,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (1:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({0,1,3}:Finset (Fin 4)).erase 0=({1,3}:Finset (Fin 4)) by decide,show ({0,1,3}:Finset (Fin 4)).erase 1=({0,3}:Finset (Fin 4)) by decide,show ({0,1,3}:Finset (Fin 4)).erase 3=({0,1}:Finset (Fin 4)) by decide] at er11
  norm_num at er11
  have e11:subsetE M ({0,1,3}:Finset (Fin 4))=(10/3:ℝ)*(surplus F B (c 0)) + (5/3:ℝ)*(surplus F B (c 1)) + (surplus F B (c 3)):=by
    linarith only [er11,v11,e10,e9,e3]
  have top12:top c ({2,3}:Finset (Fin 4))=(c 2:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact_mod_cast sorted (by decide : (2:Fin 4)≤2)
      · exact_mod_cast sorted (by decide : (2:Fin 4)≤3)
    · exact le_top c (by decide)
  have vr12:=subsetV_rec M ({2,3}:Finset (Fin 4)) (subset_univ _) (by decide) (by rw [top12]; exact act 2)
  rw [top12] at vr12
  rw [show ({2,3}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({2,3}:Finset (Fin 4)).erase 2=({3}:Finset (Fin 4)) by decide,show ({2,3}:Finset (Fin 4)).erase 3=({2}:Finset (Fin 4)) by decide] at vr12
  norm_num at vr12
  have v12:subsetV M ({2,3}:Finset (Fin 4))=(3/2:ℝ)*(surplus F B (c 2)) + (1/2:ℝ)*(surplus F B (c 3)):=by
    unfold surplus at *
    linarith only [vr12,v8,v4]
  have dr12:=subsetD_rec M hF bounds ({2,3}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({2,3}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({2,3}:Finset (Fin 4)).erase 2=({3}:Finset (Fin 4)) by decide,show ({2,3}:Finset (Fin 4)).erase 3=({2}:Finset (Fin 4)) by decide] at dr12
  norm_num at dr12
  have d12:subsetD M ({2,3}:Finset (Fin 4))=(1/2:ℝ)*(subsetG M ({2}:Finset (Fin 4))) + (1/2:ℝ)*(subsetG M ({3}:Finset (Fin 4))) + (subsetG M ({2,3}:Finset (Fin 4))):=by
    linarith only [dr12,d8,d4]
  have er12:=subsetE_rec M ({2,3}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({2,3}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({2,3}:Finset (Fin 4)).erase 2=({3}:Finset (Fin 4)) by decide,show ({2,3}:Finset (Fin 4)).erase 3=({2}:Finset (Fin 4)) by decide] at er12
  norm_num at er12
  have e12:subsetE M ({2,3}:Finset (Fin 4))=2*(surplus F B (c 2)) + (surplus F B (c 3)):=by
    linarith only [er12,v12,e8,e4]
  have top13:top c ({0,2,3}:Finset (Fin 4))=(c 0:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤0)
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤2)
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤3)
    · exact le_top c (by decide)
  have vr13:=subsetV_rec M ({0,2,3}:Finset (Fin 4)) (subset_univ _) (by decide) (by rw [top13]; exact act 0)
  rw [top13] at vr13
  rw [show ({0,2,3}:Finset (Fin 4)).card=3 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({0,2,3}:Finset (Fin 4)).erase 0=({2,3}:Finset (Fin 4)) by decide,show ({0,2,3}:Finset (Fin 4)).erase 2=({0,3}:Finset (Fin 4)) by decide,show ({0,2,3}:Finset (Fin 4)).erase 3=({0,2}:Finset (Fin 4)) by decide] at vr13
  norm_num at vr13
  have v13:subsetV M ({0,2,3}:Finset (Fin 4))=2*(surplus F B (c 0)) + (2/3:ℝ)*(surplus F B (c 2)) + (1/3:ℝ)*(surplus F B (c 3)):=by
    unfold surplus at *
    linarith only [vr13,v12,v9,v5]
  have dr13:=subsetD_rec M hF bounds ({0,2,3}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({0,2,3}:Finset (Fin 4)).card=3 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({0,2,3}:Finset (Fin 4)).erase 0=({2,3}:Finset (Fin 4)) by decide,show ({0,2,3}:Finset (Fin 4)).erase 2=({0,3}:Finset (Fin 4)) by decide,show ({0,2,3}:Finset (Fin 4)).erase 3=({0,2}:Finset (Fin 4)) by decide] at dr13
  norm_num at dr13
  have d13:subsetD M ({0,2,3}:Finset (Fin 4))=(1/3:ℝ)*(subsetG M ({0}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({2}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({0,2}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({3}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({0,3}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({2,3}:Finset (Fin 4))) + (subsetG M ({0,2,3}:Finset (Fin 4))):=by
    linarith only [dr13,d12,d9,d5]
  have er13:=subsetE_rec M ({0,2,3}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({0,2,3}:Finset (Fin 4)).card=3 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({0,2,3}:Finset (Fin 4)).erase 0=({2,3}:Finset (Fin 4)) by decide,show ({0,2,3}:Finset (Fin 4)).erase 2=({0,3}:Finset (Fin 4)) by decide,show ({0,2,3}:Finset (Fin 4)).erase 3=({0,2}:Finset (Fin 4)) by decide] at er13
  norm_num at er13
  have e13:subsetE M ({0,2,3}:Finset (Fin 4))=(10/3:ℝ)*(surplus F B (c 0)) + (5/3:ℝ)*(surplus F B (c 2)) + (surplus F B (c 3)):=by
    linarith only [er13,v13,e12,e9,e5]
  have top14:top c ({1,2,3}:Finset (Fin 4))=(c 1:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact_mod_cast sorted (by decide : (1:Fin 4)≤1)
      · exact_mod_cast sorted (by decide : (1:Fin 4)≤2)
      · exact_mod_cast sorted (by decide : (1:Fin 4)≤3)
    · exact le_top c (by decide)
  have vr14:=subsetV_rec M ({1,2,3}:Finset (Fin 4)) (subset_univ _) (by decide) (by rw [top14]; exact act 1)
  rw [top14] at vr14
  rw [show ({1,2,3}:Finset (Fin 4)).card=3 by decide,Finset.sum_insert (by decide : (1:Fin 4)∉({2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({1,2,3}:Finset (Fin 4)).erase 1=({2,3}:Finset (Fin 4)) by decide,show ({1,2,3}:Finset (Fin 4)).erase 2=({1,3}:Finset (Fin 4)) by decide,show ({1,2,3}:Finset (Fin 4)).erase 3=({1,2}:Finset (Fin 4)) by decide] at vr14
  norm_num at vr14
  have v14:subsetV M ({1,2,3}:Finset (Fin 4))=2*(surplus F B (c 1)) + (2/3:ℝ)*(surplus F B (c 2)) + (1/3:ℝ)*(surplus F B (c 3)):=by
    unfold surplus at *
    linarith only [vr14,v12,v10,v6]
  have dr14:=subsetD_rec M hF bounds ({1,2,3}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({1,2,3}:Finset (Fin 4)).card=3 by decide,Finset.sum_insert (by decide : (1:Fin 4)∉({2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({1,2,3}:Finset (Fin 4)).erase 1=({2,3}:Finset (Fin 4)) by decide,show ({1,2,3}:Finset (Fin 4)).erase 2=({1,3}:Finset (Fin 4)) by decide,show ({1,2,3}:Finset (Fin 4)).erase 3=({1,2}:Finset (Fin 4)) by decide] at dr14
  norm_num at dr14
  have d14:subsetD M ({1,2,3}:Finset (Fin 4))=(1/3:ℝ)*(subsetG M ({1}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({2}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({1,2}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({3}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({1,3}:Finset (Fin 4))) + (1/3:ℝ)*(subsetG M ({2,3}:Finset (Fin 4))) + (subsetG M ({1,2,3}:Finset (Fin 4))):=by
    linarith only [dr14,d12,d10,d6]
  have er14:=subsetE_rec M ({1,2,3}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({1,2,3}:Finset (Fin 4)).card=3 by decide,Finset.sum_insert (by decide : (1:Fin 4)∉({2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({1,2,3}:Finset (Fin 4)).erase 1=({2,3}:Finset (Fin 4)) by decide,show ({1,2,3}:Finset (Fin 4)).erase 2=({1,3}:Finset (Fin 4)) by decide,show ({1,2,3}:Finset (Fin 4)).erase 3=({1,2}:Finset (Fin 4)) by decide] at er14
  norm_num at er14
  have e14:subsetE M ({1,2,3}:Finset (Fin 4))=(10/3:ℝ)*(surplus F B (c 1)) + (5/3:ℝ)*(surplus F B (c 2)) + (surplus F B (c 3)):=by
    linarith only [er14,v14,e12,e10,e6]
  have top15:top c ({0,1,2,3}:Finset (Fin 4))=(c 0:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤0)
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤1)
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤2)
      · exact_mod_cast sorted (by decide : (0:Fin 4)≤3)
    · exact le_top c (by decide)
  have vr15:=subsetV_rec M ({0,1,2,3}:Finset (Fin 4)) (subset_univ _) (by decide) (by rw [top15]; exact act 0)
  rw [top15] at vr15
  rw [show ({0,1,2,3}:Finset (Fin 4)).card=4 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({1,2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (1:Fin 4)∉({2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({0,1,2,3}:Finset (Fin 4)).erase 0=({1,2,3}:Finset (Fin 4)) by decide,show ({0,1,2,3}:Finset (Fin 4)).erase 1=({0,2,3}:Finset (Fin 4)) by decide,show ({0,1,2,3}:Finset (Fin 4)).erase 2=({0,1,3}:Finset (Fin 4)) by decide,show ({0,1,2,3}:Finset (Fin 4)).erase 3=({0,1,2}:Finset (Fin 4)) by decide] at vr15
  norm_num at vr15
  have v15:subsetV M ({0,1,2,3}:Finset (Fin 4))=(5/2:ℝ)*(surplus F B (c 0)) + (5/6:ℝ)*(surplus F B (c 1)) + (5/12:ℝ)*(surplus F B (c 2)) + (1/4:ℝ)*(surplus F B (c 3)):=by
    unfold surplus at *
    linarith only [vr15,v14,v13,v11,v7]
  have dr15:=subsetD_rec M hF bounds ({0,1,2,3}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({0,1,2,3}:Finset (Fin 4)).card=4 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({1,2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (1:Fin 4)∉({2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({0,1,2,3}:Finset (Fin 4)).erase 0=({1,2,3}:Finset (Fin 4)) by decide,show ({0,1,2,3}:Finset (Fin 4)).erase 1=({0,2,3}:Finset (Fin 4)) by decide,show ({0,1,2,3}:Finset (Fin 4)).erase 2=({0,1,3}:Finset (Fin 4)) by decide,show ({0,1,2,3}:Finset (Fin 4)).erase 3=({0,1,2}:Finset (Fin 4)) by decide] at dr15
  norm_num at dr15
  have d15:subsetD M ({0,1,2,3}:Finset (Fin 4))=(1/4:ℝ)*(subsetG M ({0}:Finset (Fin 4))) + (1/4:ℝ)*(subsetG M ({1}:Finset (Fin 4))) + (1/6:ℝ)*(subsetG M ({0,1}:Finset (Fin 4))) + (1/4:ℝ)*(subsetG M ({2}:Finset (Fin 4))) + (1/6:ℝ)*(subsetG M ({0,2}:Finset (Fin 4))) + (1/6:ℝ)*(subsetG M ({1,2}:Finset (Fin 4))) + (1/4:ℝ)*(subsetG M ({0,1,2}:Finset (Fin 4))) + (1/4:ℝ)*(subsetG M ({3}:Finset (Fin 4))) + (1/6:ℝ)*(subsetG M ({0,3}:Finset (Fin 4))) + (1/6:ℝ)*(subsetG M ({1,3}:Finset (Fin 4))) + (1/4:ℝ)*(subsetG M ({0,1,3}:Finset (Fin 4))) + (1/6:ℝ)*(subsetG M ({2,3}:Finset (Fin 4))) + (1/4:ℝ)*(subsetG M ({0,2,3}:Finset (Fin 4))) + (1/4:ℝ)*(subsetG M ({1,2,3}:Finset (Fin 4))) + (subsetG M ({0,1,2,3}:Finset (Fin 4))):=by
    linarith only [dr15,d14,d13,d11,d7]
  have er15:=subsetE_rec M ({0,1,2,3}:Finset (Fin 4)) (subset_univ _) (by decide)
  rw [show ({0,1,2,3}:Finset (Fin 4)).card=4 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({1,2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (1:Fin 4)∉({2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton,show ({0,1,2,3}:Finset (Fin 4)).erase 0=({1,2,3}:Finset (Fin 4)) by decide,show ({0,1,2,3}:Finset (Fin 4)).erase 1=({0,2,3}:Finset (Fin 4)) by decide,show ({0,1,2,3}:Finset (Fin 4)).erase 2=({0,1,3}:Finset (Fin 4)) by decide,show ({0,1,2,3}:Finset (Fin 4)).erase 3=({0,1,2}:Finset (Fin 4)) by decide] at er15
  norm_num at er15
  have e15:subsetE M ({0,1,2,3}:Finset (Fin 4))=5*(surplus F B (c 0)) + (5/2:ℝ)*(surplus F B (c 1)) + (3/2:ℝ)*(surplus F B (c 2)) + (surplus F B (c 3)):=by
    linarith only [er15,v15,e14,e13,e11,e7]
  -- Exact rational dual certificate: each used row is a consequence of the actual recurrences.
  have row0:-1*(F 0) + (deficit F B (c 0)) + (surplus F B (c 0))≤0:=by
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 0))]
  have row3:-1*(F B) + 3*(deficit F B (c 0)) + 2*(surplus F B (c 0))≤0:=by
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 0)) (bounds 0 (mem_univ _)) muB (act 0)).2.2.2]
  have row7:-1*(F 0) + (deficit F B (c 1)) + (surplus F B (c 1))≤0:=by
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 1))]
  have row10:-1*(F B) + 3*(deficit F B (c 1)) + 2*(surplus F B (c 1))≤0:=by
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 1)) (bounds 1 (mem_univ _)) muB (act 1)).2.2.2]
  have row14:-1*(F 0) + (deficit F B (c 2)) + (surplus F B (c 2))≤0:=by
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 2))]
  have row15:-1*B + (F 0) + (deficit F B (c 2))≤0:=by
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 2:ℝ)]
  have row17:-1*(F B) + 3*(deficit F B (c 2)) + 2*(surplus F B (c 2))≤0:=by
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 2)) (bounds 2 (mem_univ _)) muB (act 2)).2.2.2]
  have row24:-1*(F B) + 3*(deficit F B (c 3)) + 2*(surplus F B (c 3))≤0:=by
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 3)) (bounds 3 (mem_univ _)) muB (act 3)).2.2.2]
  have row27:-1*(surplus F B (c 0)) + (subsetG M ({0}:Finset (Fin 4)))≤0:=by
    have A:=subsetG_le_V M ({0}:Finset (Fin 4))
    rw [v1] at A
    linarith only [A]
  have row29:-1*(surplus F B (c 1)) + (subsetG M ({1}:Finset (Fin 4)))≤0:=by
    have A:=subsetG_le_V M ({1}:Finset (Fin 4))
    rw [v2] at A
    linarith only [A]
  have row30:(-1/2:ℝ)*(deficit F B (c 0)) + (-1/2:ℝ)*(deficit F B (c 1)) + (subsetG M ({0,1}:Finset (Fin 4)))≤0:=by
    have A:=subsetG_le_x M hF muB ({0,1}:Finset (Fin 4)) (subset_univ _) (by decide) (fun i _=>act i)
    unfold xAvg average at A
    rw [show ({0,1}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({1}:Finset (Fin 4))),Finset.sum_singleton] at A
    norm_num at A
    linarith only [A]
  have row31:(-3/2:ℝ)*(surplus F B (c 0)) + (-1/2:ℝ)*(surplus F B (c 1)) + (subsetG M ({0,1}:Finset (Fin 4)))≤0:=by
    have A:=subsetG_le_V M ({0,1}:Finset (Fin 4))
    rw [v3] at A
    linarith only [A]
  have row33:-1*(surplus F B (c 2)) + (subsetG M ({2}:Finset (Fin 4)))≤0:=by
    have A:=subsetG_le_V M ({2}:Finset (Fin 4))
    rw [v4] at A
    linarith only [A]
  have row34:(-1/2:ℝ)*(deficit F B (c 0)) + (-1/2:ℝ)*(deficit F B (c 2)) + (subsetG M ({0,2}:Finset (Fin 4)))≤0:=by
    have A:=subsetG_le_x M hF muB ({0,2}:Finset (Fin 4)) (subset_univ _) (by decide) (fun i _=>act i)
    unfold xAvg average at A
    rw [show ({0,2}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({2}:Finset (Fin 4))),Finset.sum_singleton] at A
    norm_num at A
    linarith only [A]
  have row36:(-1/2:ℝ)*(deficit F B (c 1)) + (-1/2:ℝ)*(deficit F B (c 2)) + (subsetG M ({1,2}:Finset (Fin 4)))≤0:=by
    have A:=subsetG_le_x M hF muB ({1,2}:Finset (Fin 4)) (subset_univ _) (by decide) (fun i _=>act i)
    unfold xAvg average at A
    rw [show ({1,2}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (1:Fin 4)∉({2}:Finset (Fin 4))),Finset.sum_singleton] at A
    norm_num at A
    linarith only [A]
  have row38:(-1/3:ℝ)*(deficit F B (c 0)) + (-1/3:ℝ)*(deficit F B (c 1)) + (-1/3:ℝ)*(deficit F B (c 2)) + (subsetG M ({0,1,2}:Finset (Fin 4)))≤0:=by
    have A:=subsetG_le_x M hF muB ({0,1,2}:Finset (Fin 4)) (subset_univ _) (by decide) (fun i _=>act i)
    unfold xAvg average at A
    rw [show ({0,1,2}:Finset (Fin 4)).card=3 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({1,2}:Finset (Fin 4))),Finset.sum_insert (by decide : (1:Fin 4)∉({2}:Finset (Fin 4))),Finset.sum_singleton] at A
    norm_num at A
    linarith only [A]
  have row41:-1*(surplus F B (c 3)) + (subsetG M ({3}:Finset (Fin 4)))≤0:=by
    have A:=subsetG_le_V M ({3}:Finset (Fin 4))
    rw [v8] at A
    linarith only [A]
  have row43:(-3/2:ℝ)*(surplus F B (c 0)) + (-1/2:ℝ)*(surplus F B (c 3)) + (subsetG M ({0,3}:Finset (Fin 4)))≤0:=by
    have A:=subsetG_le_V M ({0,3}:Finset (Fin 4))
    rw [v9] at A
    linarith only [A]
  have row45:(-3/2:ℝ)*(surplus F B (c 1)) + (-1/2:ℝ)*(surplus F B (c 3)) + (subsetG M ({1,3}:Finset (Fin 4)))≤0:=by
    have A:=subsetG_le_V M ({1,3}:Finset (Fin 4))
    rw [v10] at A
    linarith only [A]
  have row46:(-1/3:ℝ)*(deficit F B (c 0)) + (-1/3:ℝ)*(deficit F B (c 1)) + (-1/3:ℝ)*(deficit F B (c 3)) + (subsetG M ({0,1,3}:Finset (Fin 4)))≤0:=by
    have A:=subsetG_le_x M hF muB ({0,1,3}:Finset (Fin 4)) (subset_univ _) (by decide) (fun i _=>act i)
    unfold xAvg average at A
    rw [show ({0,1,3}:Finset (Fin 4)).card=3 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({1,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (1:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton] at A
    norm_num at A
    linarith only [A]
  have row48:(-1/2:ℝ)*(deficit F B (c 2)) + (-1/2:ℝ)*(deficit F B (c 3)) + (subsetG M ({2,3}:Finset (Fin 4)))≤0:=by
    have A:=subsetG_le_x M hF muB ({2,3}:Finset (Fin 4)) (subset_univ _) (by decide) (fun i _=>act i)
    unfold xAvg average at A
    rw [show ({2,3}:Finset (Fin 4)).card=2 by decide,Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton] at A
    norm_num at A
    linarith only [A]
  have row49:(-3/2:ℝ)*(surplus F B (c 2)) + (-1/2:ℝ)*(surplus F B (c 3)) + (subsetG M ({2,3}:Finset (Fin 4)))≤0:=by
    have A:=subsetG_le_V M ({2,3}:Finset (Fin 4))
    rw [v12] at A
    linarith only [A]
  have row50:(-1/3:ℝ)*(deficit F B (c 0)) + (-1/3:ℝ)*(deficit F B (c 2)) + (-1/3:ℝ)*(deficit F B (c 3)) + (subsetG M ({0,2,3}:Finset (Fin 4)))≤0:=by
    have A:=subsetG_le_x M hF muB ({0,2,3}:Finset (Fin 4)) (subset_univ _) (by decide) (fun i _=>act i)
    unfold xAvg average at A
    rw [show ({0,2,3}:Finset (Fin 4)).card=3 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton] at A
    norm_num at A
    linarith only [A]
  have row52:(-1/3:ℝ)*(deficit F B (c 1)) + (-1/3:ℝ)*(deficit F B (c 2)) + (-1/3:ℝ)*(deficit F B (c 3)) + (subsetG M ({1,2,3}:Finset (Fin 4)))≤0:=by
    have A:=subsetG_le_x M hF muB ({1,2,3}:Finset (Fin 4)) (subset_univ _) (by decide) (fun i _=>act i)
    unfold xAvg average at A
    rw [show ({1,2,3}:Finset (Fin 4)).card=3 by decide,Finset.sum_insert (by decide : (1:Fin 4)∉({2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton] at A
    norm_num at A
    linarith only [A]
  have row54:(-1/4:ℝ)*(deficit F B (c 0)) + (-1/4:ℝ)*(deficit F B (c 1)) + (-1/4:ℝ)*(deficit F B (c 2)) + (-1/4:ℝ)*(deficit F B (c 3)) + (subsetG M ({0,1,2,3}:Finset (Fin 4)))≤0:=by
    have A:=subsetG_le_x M hF muB ({0,1,2,3}:Finset (Fin 4)) (subset_univ _) (by decide) (fun i _=>act i)
    unfold xAvg average at A
    rw [show ({0,1,2,3}:Finset (Fin 4)).card=4 by decide,Finset.sum_insert (by decide : (0:Fin 4)∉({1,2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (1:Fin 4)∉({2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton] at A
    norm_num at A
    linarith only [A]
  have cert:(-7/410:ℝ)*B + (-7/410:ℝ)*(F B) + (-7/1230:ℝ)*(surplus F B (c 0)) + (-7/2460:ℝ)*(surplus F B (c 1)) + (-7/4100:ℝ)*(surplus F B (c 2)) + (-7/6150:ℝ)*(surplus F B (c 3)) + (1/120:ℝ)*(subsetG M ({0}:Finset (Fin 4))) + (1/120:ℝ)*(subsetG M ({1}:Finset (Fin 4))) + (1/180:ℝ)*(subsetG M ({0,1}:Finset (Fin 4))) + (1/120:ℝ)*(subsetG M ({2}:Finset (Fin 4))) + (1/180:ℝ)*(subsetG M ({0,2}:Finset (Fin 4))) + (1/180:ℝ)*(subsetG M ({1,2}:Finset (Fin 4))) + (1/120:ℝ)*(subsetG M ({0,1,2}:Finset (Fin 4))) + (1/120:ℝ)*(subsetG M ({3}:Finset (Fin 4))) + (1/180:ℝ)*(subsetG M ({0,3}:Finset (Fin 4))) + (1/180:ℝ)*(subsetG M ({1,3}:Finset (Fin 4))) + (1/120:ℝ)*(subsetG M ({0,1,3}:Finset (Fin 4))) + (1/180:ℝ)*(subsetG M ({2,3}:Finset (Fin 4))) + (1/120:ℝ)*(subsetG M ({0,2,3}:Finset (Fin 4))) + (1/120:ℝ)*(subsetG M ({1,2,3}:Finset (Fin 4))) + (1/30:ℝ)*(subsetG M ({0,1,2,3}:Finset (Fin 4)))≤0:=by
    linear_combination (2383/369000:ℝ)*row0 + (869/184500:ℝ)*row3 + (383/73800:ℝ)*row7 + (947/184500:ℝ)*row10 + (1001/184500:ℝ)*row14 + (7/410:ℝ)*row15 + (73/92250:ℝ)*row17 + (33/5125:ℝ)*row24 + (1/120:ℝ)*row27 + (1/120:ℝ)*row29 + (211/92250:ℝ)*row30 + (67/20500:ℝ)*row31 + (1/120:ℝ)*row33 + (1/180:ℝ)*row34 + (1/180:ℝ)*row36 + (1/120:ℝ)*row38 + (1/120:ℝ)*row41 + (1/180:ℝ)*row43 + (1/180:ℝ)*row45 + (1/120:ℝ)*row46 + (163/30750:ℝ)*row48 + (47/184500:ℝ)*row49 + (1/120:ℝ)*row50 + (1/120:ℝ)*row52 + (1/30:ℝ)*row54
  have E:(univ:Finset (Fin 4))=({0,1,2,3}:Finset (Fin 4)):=by decide
  rw [congrArg (fun T=>M.RB T) E,congrArg (fun T=>M.HB T) E]
  have EE:=e15
  have DD:=d15
  unfold subsetE base at EE
  unfold subsetD at DD
  rw [show ({0,1,2,3}:Finset (Fin 4)).card=4 by decide] at EE DD
  norm_num at EE DD
  linarith only [EE,DD,cert]


variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_4_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=4)
    (active:∀ i∈S,B≤F (c i)):
    198*M.RB S≤205*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 4 S card
  have vu:(univ:Finset (Fin 4)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 4)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 4, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=exact_active_4_sorted Q hF muB vb va sort
  change 198*M.RB (univ.map v)≤205*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_4_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (card:(activeSet F B c S).card=4):
    198*M.RB S≤205*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=active_4_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) card
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_4_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=4 → 198*revealedOrder G≤205*hiddenOrder G:=by
  dsimp only
  intro card
  let F:=integralStage P X
  let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
  let G:=oneRandomStages F c x
  have shape:=integrable_stage_shape P X hx ix px
  have xu:x∉U:=by simp [U]
  have bu:b∉U:=by simp [U]
  have ub:∀ i∈U,(c i:ℝ)≤(c b:ℝ):=by
    intro i hi
    exact bounds i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  let Q:=actualRecurrences F shape c x b bx U xu bu ub
  have H:=active_4_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl card
  change 198*revTest G id (insert b (insert x U))≤205*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  rw [E] at H
  change 198*revealedOrder G≤205*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms active_4_exact_bound
#print axioms active_4_pruned_bound
#print axioms actual_integrable_4_active

#print axioms exact_active_4_sorted
end
end HeterogeneousSure
end OrderValue
