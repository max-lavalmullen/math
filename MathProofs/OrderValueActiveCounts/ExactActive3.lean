import MathProofs.OrderValueActiveCounts.ActiveSubset
import MathProofs.OrderValueActiveCounts.SortedRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Sharp active-cardinality certificate on descending labeled sure payoffs. -/
theorem exact_active_3_sorted {F:ℝ→ℝ}{c:Fin 3→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 3)),(c i:ℝ)≤B)
    (act:∀ i:Fin 3, B≤F (c i))(sorted:Antitone c):
    131*M.RB univ≤136*M.HB univ:=by
  have v0:=subsetV_empty M muB
  have d0:=subsetD_empty M muB
  have e0:=subsetE_empty M muB
  have top1:top c ({0}:Finset (Fin 3))=(c 0:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl
      · exact_mod_cast sorted (by decide : (0:Fin 3)≤0)
    · exact le_top c (by decide)
  have vr1:=subsetV_rec M ({0}:Finset (Fin 3)) (subset_univ _) (by decide) (by rw [top1]; exact act 0)
  rw [top1] at vr1
  rw [show ({0}:Finset (Fin 3)).card=1 by decide,Finset.sum_singleton,show ({0}:Finset (Fin 3)).erase 0=(∅:Finset (Fin 3)) by decide] at vr1
  norm_num at vr1
  have v1:subsetV M ({0}:Finset (Fin 3))=(surplus F B (c 0)):=by
    unfold surplus at *
    linarith only [vr1,v0]
  have dr1:=subsetD_rec M hF bounds ({0}:Finset (Fin 3)) (subset_univ _) (by decide)
  rw [show ({0}:Finset (Fin 3)).card=1 by decide,Finset.sum_singleton,show ({0}:Finset (Fin 3)).erase 0=(∅:Finset (Fin 3)) by decide] at dr1
  norm_num at dr1
  have d1:subsetD M ({0}:Finset (Fin 3))=(subsetG M ({0}:Finset (Fin 3))):=by
    linarith only [dr1,d0]
  have er1:=subsetE_rec M ({0}:Finset (Fin 3)) (subset_univ _) (by decide)
  rw [show ({0}:Finset (Fin 3)).card=1 by decide,Finset.sum_singleton,show ({0}:Finset (Fin 3)).erase 0=(∅:Finset (Fin 3)) by decide] at er1
  norm_num at er1
  have e1:subsetE M ({0}:Finset (Fin 3))=(surplus F B (c 0)):=by
    linarith only [er1,v1,e0]
  have top2:top c ({1}:Finset (Fin 3))=(c 1:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl
      · exact_mod_cast sorted (by decide : (1:Fin 3)≤1)
    · exact le_top c (by decide)
  have vr2:=subsetV_rec M ({1}:Finset (Fin 3)) (subset_univ _) (by decide) (by rw [top2]; exact act 1)
  rw [top2] at vr2
  rw [show ({1}:Finset (Fin 3)).card=1 by decide,Finset.sum_singleton,show ({1}:Finset (Fin 3)).erase 1=(∅:Finset (Fin 3)) by decide] at vr2
  norm_num at vr2
  have v2:subsetV M ({1}:Finset (Fin 3))=(surplus F B (c 1)):=by
    unfold surplus at *
    linarith only [vr2,v0]
  have dr2:=subsetD_rec M hF bounds ({1}:Finset (Fin 3)) (subset_univ _) (by decide)
  rw [show ({1}:Finset (Fin 3)).card=1 by decide,Finset.sum_singleton,show ({1}:Finset (Fin 3)).erase 1=(∅:Finset (Fin 3)) by decide] at dr2
  norm_num at dr2
  have d2:subsetD M ({1}:Finset (Fin 3))=(subsetG M ({1}:Finset (Fin 3))):=by
    linarith only [dr2,d0]
  have er2:=subsetE_rec M ({1}:Finset (Fin 3)) (subset_univ _) (by decide)
  rw [show ({1}:Finset (Fin 3)).card=1 by decide,Finset.sum_singleton,show ({1}:Finset (Fin 3)).erase 1=(∅:Finset (Fin 3)) by decide] at er2
  norm_num at er2
  have e2:subsetE M ({1}:Finset (Fin 3))=(surplus F B (c 1)):=by
    linarith only [er2,v2,e0]
  have top3:top c ({0,1}:Finset (Fin 3))=(c 0:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact_mod_cast sorted (by decide : (0:Fin 3)≤0)
      · exact_mod_cast sorted (by decide : (0:Fin 3)≤1)
    · exact le_top c (by decide)
  have vr3:=subsetV_rec M ({0,1}:Finset (Fin 3)) (subset_univ _) (by decide) (by rw [top3]; exact act 0)
  rw [top3] at vr3
  rw [show ({0,1}:Finset (Fin 3)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 3)∉({1}:Finset (Fin 3))),Finset.sum_singleton,show ({0,1}:Finset (Fin 3)).erase 0=({1}:Finset (Fin 3)) by decide,show ({0,1}:Finset (Fin 3)).erase 1=({0}:Finset (Fin 3)) by decide] at vr3
  norm_num at vr3
  have v3:subsetV M ({0,1}:Finset (Fin 3))=(3/2:ℝ)*(surplus F B (c 0)) + (1/2:ℝ)*(surplus F B (c 1)):=by
    unfold surplus at *
    linarith only [vr3,v2,v1]
  have dr3:=subsetD_rec M hF bounds ({0,1}:Finset (Fin 3)) (subset_univ _) (by decide)
  rw [show ({0,1}:Finset (Fin 3)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 3)∉({1}:Finset (Fin 3))),Finset.sum_singleton,show ({0,1}:Finset (Fin 3)).erase 0=({1}:Finset (Fin 3)) by decide,show ({0,1}:Finset (Fin 3)).erase 1=({0}:Finset (Fin 3)) by decide] at dr3
  norm_num at dr3
  have d3:subsetD M ({0,1}:Finset (Fin 3))=(1/2:ℝ)*(subsetG M ({0}:Finset (Fin 3))) + (1/2:ℝ)*(subsetG M ({1}:Finset (Fin 3))) + (subsetG M ({0,1}:Finset (Fin 3))):=by
    linarith only [dr3,d2,d1]
  have er3:=subsetE_rec M ({0,1}:Finset (Fin 3)) (subset_univ _) (by decide)
  rw [show ({0,1}:Finset (Fin 3)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 3)∉({1}:Finset (Fin 3))),Finset.sum_singleton,show ({0,1}:Finset (Fin 3)).erase 0=({1}:Finset (Fin 3)) by decide,show ({0,1}:Finset (Fin 3)).erase 1=({0}:Finset (Fin 3)) by decide] at er3
  norm_num at er3
  have e3:subsetE M ({0,1}:Finset (Fin 3))=2*(surplus F B (c 0)) + (surplus F B (c 1)):=by
    linarith only [er3,v3,e2,e1]
  have top4:top c ({2}:Finset (Fin 3))=(c 2:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl
      · exact_mod_cast sorted (by decide : (2:Fin 3)≤2)
    · exact le_top c (by decide)
  have vr4:=subsetV_rec M ({2}:Finset (Fin 3)) (subset_univ _) (by decide) (by rw [top4]; exact act 2)
  rw [top4] at vr4
  rw [show ({2}:Finset (Fin 3)).card=1 by decide,Finset.sum_singleton,show ({2}:Finset (Fin 3)).erase 2=(∅:Finset (Fin 3)) by decide] at vr4
  norm_num at vr4
  have v4:subsetV M ({2}:Finset (Fin 3))=(surplus F B (c 2)):=by
    unfold surplus at *
    linarith only [vr4,v0]
  have dr4:=subsetD_rec M hF bounds ({2}:Finset (Fin 3)) (subset_univ _) (by decide)
  rw [show ({2}:Finset (Fin 3)).card=1 by decide,Finset.sum_singleton,show ({2}:Finset (Fin 3)).erase 2=(∅:Finset (Fin 3)) by decide] at dr4
  norm_num at dr4
  have d4:subsetD M ({2}:Finset (Fin 3))=(subsetG M ({2}:Finset (Fin 3))):=by
    linarith only [dr4,d0]
  have er4:=subsetE_rec M ({2}:Finset (Fin 3)) (subset_univ _) (by decide)
  rw [show ({2}:Finset (Fin 3)).card=1 by decide,Finset.sum_singleton,show ({2}:Finset (Fin 3)).erase 2=(∅:Finset (Fin 3)) by decide] at er4
  norm_num at er4
  have e4:subsetE M ({2}:Finset (Fin 3))=(surplus F B (c 2)):=by
    linarith only [er4,v4,e0]
  have top5:top c ({0,2}:Finset (Fin 3))=(c 0:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact_mod_cast sorted (by decide : (0:Fin 3)≤0)
      · exact_mod_cast sorted (by decide : (0:Fin 3)≤2)
    · exact le_top c (by decide)
  have vr5:=subsetV_rec M ({0,2}:Finset (Fin 3)) (subset_univ _) (by decide) (by rw [top5]; exact act 0)
  rw [top5] at vr5
  rw [show ({0,2}:Finset (Fin 3)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 3)∉({2}:Finset (Fin 3))),Finset.sum_singleton,show ({0,2}:Finset (Fin 3)).erase 0=({2}:Finset (Fin 3)) by decide,show ({0,2}:Finset (Fin 3)).erase 2=({0}:Finset (Fin 3)) by decide] at vr5
  norm_num at vr5
  have v5:subsetV M ({0,2}:Finset (Fin 3))=(3/2:ℝ)*(surplus F B (c 0)) + (1/2:ℝ)*(surplus F B (c 2)):=by
    unfold surplus at *
    linarith only [vr5,v4,v1]
  have dr5:=subsetD_rec M hF bounds ({0,2}:Finset (Fin 3)) (subset_univ _) (by decide)
  rw [show ({0,2}:Finset (Fin 3)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 3)∉({2}:Finset (Fin 3))),Finset.sum_singleton,show ({0,2}:Finset (Fin 3)).erase 0=({2}:Finset (Fin 3)) by decide,show ({0,2}:Finset (Fin 3)).erase 2=({0}:Finset (Fin 3)) by decide] at dr5
  norm_num at dr5
  have d5:subsetD M ({0,2}:Finset (Fin 3))=(1/2:ℝ)*(subsetG M ({0}:Finset (Fin 3))) + (1/2:ℝ)*(subsetG M ({2}:Finset (Fin 3))) + (subsetG M ({0,2}:Finset (Fin 3))):=by
    linarith only [dr5,d4,d1]
  have er5:=subsetE_rec M ({0,2}:Finset (Fin 3)) (subset_univ _) (by decide)
  rw [show ({0,2}:Finset (Fin 3)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 3)∉({2}:Finset (Fin 3))),Finset.sum_singleton,show ({0,2}:Finset (Fin 3)).erase 0=({2}:Finset (Fin 3)) by decide,show ({0,2}:Finset (Fin 3)).erase 2=({0}:Finset (Fin 3)) by decide] at er5
  norm_num at er5
  have e5:subsetE M ({0,2}:Finset (Fin 3))=2*(surplus F B (c 0)) + (surplus F B (c 2)):=by
    linarith only [er5,v5,e4,e1]
  have top6:top c ({1,2}:Finset (Fin 3))=(c 1:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact_mod_cast sorted (by decide : (1:Fin 3)≤1)
      · exact_mod_cast sorted (by decide : (1:Fin 3)≤2)
    · exact le_top c (by decide)
  have vr6:=subsetV_rec M ({1,2}:Finset (Fin 3)) (subset_univ _) (by decide) (by rw [top6]; exact act 1)
  rw [top6] at vr6
  rw [show ({1,2}:Finset (Fin 3)).card=2 by decide,Finset.sum_insert (by decide : (1:Fin 3)∉({2}:Finset (Fin 3))),Finset.sum_singleton,show ({1,2}:Finset (Fin 3)).erase 1=({2}:Finset (Fin 3)) by decide,show ({1,2}:Finset (Fin 3)).erase 2=({1}:Finset (Fin 3)) by decide] at vr6
  norm_num at vr6
  have v6:subsetV M ({1,2}:Finset (Fin 3))=(3/2:ℝ)*(surplus F B (c 1)) + (1/2:ℝ)*(surplus F B (c 2)):=by
    unfold surplus at *
    linarith only [vr6,v4,v2]
  have dr6:=subsetD_rec M hF bounds ({1,2}:Finset (Fin 3)) (subset_univ _) (by decide)
  rw [show ({1,2}:Finset (Fin 3)).card=2 by decide,Finset.sum_insert (by decide : (1:Fin 3)∉({2}:Finset (Fin 3))),Finset.sum_singleton,show ({1,2}:Finset (Fin 3)).erase 1=({2}:Finset (Fin 3)) by decide,show ({1,2}:Finset (Fin 3)).erase 2=({1}:Finset (Fin 3)) by decide] at dr6
  norm_num at dr6
  have d6:subsetD M ({1,2}:Finset (Fin 3))=(1/2:ℝ)*(subsetG M ({1}:Finset (Fin 3))) + (1/2:ℝ)*(subsetG M ({2}:Finset (Fin 3))) + (subsetG M ({1,2}:Finset (Fin 3))):=by
    linarith only [dr6,d4,d2]
  have er6:=subsetE_rec M ({1,2}:Finset (Fin 3)) (subset_univ _) (by decide)
  rw [show ({1,2}:Finset (Fin 3)).card=2 by decide,Finset.sum_insert (by decide : (1:Fin 3)∉({2}:Finset (Fin 3))),Finset.sum_singleton,show ({1,2}:Finset (Fin 3)).erase 1=({2}:Finset (Fin 3)) by decide,show ({1,2}:Finset (Fin 3)).erase 2=({1}:Finset (Fin 3)) by decide] at er6
  norm_num at er6
  have e6:subsetE M ({1,2}:Finset (Fin 3))=2*(surplus F B (c 1)) + (surplus F B (c 2)):=by
    linarith only [er6,v6,e4,e2]
  have top7:top c ({0,1,2}:Finset (Fin 3))=(c 0:ℝ):=by
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg _)
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact_mod_cast sorted (by decide : (0:Fin 3)≤0)
      · exact_mod_cast sorted (by decide : (0:Fin 3)≤1)
      · exact_mod_cast sorted (by decide : (0:Fin 3)≤2)
    · exact le_top c (by decide)
  have vr7:=subsetV_rec M ({0,1,2}:Finset (Fin 3)) (subset_univ _) (by decide) (by rw [top7]; exact act 0)
  rw [top7] at vr7
  rw [show ({0,1,2}:Finset (Fin 3)).card=3 by decide,Finset.sum_insert (by decide : (0:Fin 3)∉({1,2}:Finset (Fin 3))),Finset.sum_insert (by decide : (1:Fin 3)∉({2}:Finset (Fin 3))),Finset.sum_singleton,show ({0,1,2}:Finset (Fin 3)).erase 0=({1,2}:Finset (Fin 3)) by decide,show ({0,1,2}:Finset (Fin 3)).erase 1=({0,2}:Finset (Fin 3)) by decide,show ({0,1,2}:Finset (Fin 3)).erase 2=({0,1}:Finset (Fin 3)) by decide] at vr7
  norm_num at vr7
  have v7:subsetV M ({0,1,2}:Finset (Fin 3))=2*(surplus F B (c 0)) + (2/3:ℝ)*(surplus F B (c 1)) + (1/3:ℝ)*(surplus F B (c 2)):=by
    unfold surplus at *
    linarith only [vr7,v6,v5,v3]
  have dr7:=subsetD_rec M hF bounds ({0,1,2}:Finset (Fin 3)) (subset_univ _) (by decide)
  rw [show ({0,1,2}:Finset (Fin 3)).card=3 by decide,Finset.sum_insert (by decide : (0:Fin 3)∉({1,2}:Finset (Fin 3))),Finset.sum_insert (by decide : (1:Fin 3)∉({2}:Finset (Fin 3))),Finset.sum_singleton,show ({0,1,2}:Finset (Fin 3)).erase 0=({1,2}:Finset (Fin 3)) by decide,show ({0,1,2}:Finset (Fin 3)).erase 1=({0,2}:Finset (Fin 3)) by decide,show ({0,1,2}:Finset (Fin 3)).erase 2=({0,1}:Finset (Fin 3)) by decide] at dr7
  norm_num at dr7
  have d7:subsetD M ({0,1,2}:Finset (Fin 3))=(1/3:ℝ)*(subsetG M ({0}:Finset (Fin 3))) + (1/3:ℝ)*(subsetG M ({1}:Finset (Fin 3))) + (1/3:ℝ)*(subsetG M ({0,1}:Finset (Fin 3))) + (1/3:ℝ)*(subsetG M ({2}:Finset (Fin 3))) + (1/3:ℝ)*(subsetG M ({0,2}:Finset (Fin 3))) + (1/3:ℝ)*(subsetG M ({1,2}:Finset (Fin 3))) + (subsetG M ({0,1,2}:Finset (Fin 3))):=by
    linarith only [dr7,d6,d5,d3]
  have er7:=subsetE_rec M ({0,1,2}:Finset (Fin 3)) (subset_univ _) (by decide)
  rw [show ({0,1,2}:Finset (Fin 3)).card=3 by decide,Finset.sum_insert (by decide : (0:Fin 3)∉({1,2}:Finset (Fin 3))),Finset.sum_insert (by decide : (1:Fin 3)∉({2}:Finset (Fin 3))),Finset.sum_singleton,show ({0,1,2}:Finset (Fin 3)).erase 0=({1,2}:Finset (Fin 3)) by decide,show ({0,1,2}:Finset (Fin 3)).erase 1=({0,2}:Finset (Fin 3)) by decide,show ({0,1,2}:Finset (Fin 3)).erase 2=({0,1}:Finset (Fin 3)) by decide] at er7
  norm_num at er7
  have e7:subsetE M ({0,1,2}:Finset (Fin 3))=(10/3:ℝ)*(surplus F B (c 0)) + (5/3:ℝ)*(surplus F B (c 1)) + (surplus F B (c 2)):=by
    linarith only [er7,v7,e6,e5,e3]
  -- Exact rational dual certificate: each used row is a consequence of the actual recurrences.
  have row3:-1*(F B) + 3*(deficit F B (c 0)) + 2*(surplus F B (c 0))≤0:=by
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 0)) (bounds 0 (mem_univ _)) muB (act 0)).2.2.2]
  have row9:-1*B + 2*(deficit F B (c 1)) + (surplus F B (c 1))≤0:=by
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 1)) (bounds 1 (mem_univ _)) muB (act 1)).2.2.1]
  have row10:-1*(F B) + 3*(deficit F B (c 1)) + 2*(surplus F B (c 1))≤0:=by
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 1)) (bounds 1 (mem_univ _)) muB (act 1)).2.2.2]
  have row13:-1*(surplus F B (c 1)) + (surplus F B (c 2))≤0:=by
    have Q:(c 2:ℝ)≤c 1:=by exact_mod_cast sorted (by decide : (1:Fin 3)≤2)
    unfold surplus
    linarith only [hF.mono Q]
  have row16:-1*B + 2*(deficit F B (c 2)) + (surplus F B (c 2))≤0:=by
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 2)) (bounds 2 (mem_univ _)) muB (act 2)).2.2.1]
  have row20:-1*(surplus F B (c 0)) + (subsetG M ({0}:Finset (Fin 3)))≤0:=by
    have A:=subsetG_le_V M ({0}:Finset (Fin 3))
    rw [v1] at A
    linarith only [A]
  have row22:-1*(surplus F B (c 1)) + (subsetG M ({1}:Finset (Fin 3)))≤0:=by
    have A:=subsetG_le_V M ({1}:Finset (Fin 3))
    rw [v2] at A
    linarith only [A]
  have row23:(-1/2:ℝ)*(deficit F B (c 0)) + (-1/2:ℝ)*(deficit F B (c 1)) + (subsetG M ({0,1}:Finset (Fin 3)))≤0:=by
    have A:=subsetG_le_x M hF muB ({0,1}:Finset (Fin 3)) (subset_univ _) (by decide) (fun i _=>act i)
    unfold xAvg average at A
    rw [show ({0,1}:Finset (Fin 3)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 3)∉({1}:Finset (Fin 3))),Finset.sum_singleton] at A
    norm_num at A
    linarith only [A]
  have row26:-1*(surplus F B (c 2)) + (subsetG M ({2}:Finset (Fin 3)))≤0:=by
    have A:=subsetG_le_V M ({2}:Finset (Fin 3))
    rw [v4] at A
    linarith only [A]
  have row27:(-1/2:ℝ)*(deficit F B (c 0)) + (-1/2:ℝ)*(deficit F B (c 2)) + (subsetG M ({0,2}:Finset (Fin 3)))≤0:=by
    have A:=subsetG_le_x M hF muB ({0,2}:Finset (Fin 3)) (subset_univ _) (by decide) (fun i _=>act i)
    unfold xAvg average at A
    rw [show ({0,2}:Finset (Fin 3)).card=2 by decide,Finset.sum_insert (by decide : (0:Fin 3)∉({2}:Finset (Fin 3))),Finset.sum_singleton] at A
    norm_num at A
    linarith only [A]
  have row28:(-3/2:ℝ)*(surplus F B (c 0)) + (-1/2:ℝ)*(surplus F B (c 2)) + (subsetG M ({0,2}:Finset (Fin 3)))≤0:=by
    have A:=subsetG_le_V M ({0,2}:Finset (Fin 3))
    rw [v5] at A
    linarith only [A]
  have row29:(-1/2:ℝ)*(deficit F B (c 1)) + (-1/2:ℝ)*(deficit F B (c 2)) + (subsetG M ({1,2}:Finset (Fin 3)))≤0:=by
    have A:=subsetG_le_x M hF muB ({1,2}:Finset (Fin 3)) (subset_univ _) (by decide) (fun i _=>act i)
    unfold xAvg average at A
    rw [show ({1,2}:Finset (Fin 3)).card=2 by decide,Finset.sum_insert (by decide : (1:Fin 3)∉({2}:Finset (Fin 3))),Finset.sum_singleton] at A
    norm_num at A
    linarith only [A]
  have row30:(-3/2:ℝ)*(surplus F B (c 1)) + (-1/2:ℝ)*(surplus F B (c 2)) + (subsetG M ({1,2}:Finset (Fin 3)))≤0:=by
    have A:=subsetG_le_V M ({1,2}:Finset (Fin 3))
    rw [v6] at A
    linarith only [A]
  have row31:(-1/3:ℝ)*(deficit F B (c 0)) + (-1/3:ℝ)*(deficit F B (c 1)) + (-1/3:ℝ)*(deficit F B (c 2)) + (subsetG M ({0,1,2}:Finset (Fin 3)))≤0:=by
    have A:=subsetG_le_x M hF muB ({0,1,2}:Finset (Fin 3)) (subset_univ _) (by decide) (fun i _=>act i)
    unfold xAvg average at A
    rw [show ({0,1,2}:Finset (Fin 3)).card=3 by decide,Finset.sum_insert (by decide : (0:Fin 3)∉({1,2}:Finset (Fin 3))),Finset.sum_insert (by decide : (1:Fin 3)∉({2}:Finset (Fin 3))),Finset.sum_singleton] at A
    norm_num at A
    linarith only [A]
  have cert:(-5/272:ℝ)*B + (-5/272:ℝ)*(F B) + (-5/816:ℝ)*(surplus F B (c 0)) + (-5/1632:ℝ)*(surplus F B (c 1)) + (-1/544:ℝ)*(surplus F B (c 2)) + (1/60:ℝ)*(subsetG M ({0}:Finset (Fin 3))) + (1/60:ℝ)*(subsetG M ({1}:Finset (Fin 3))) + (1/60:ℝ)*(subsetG M ({0,1}:Finset (Fin 3))) + (1/60:ℝ)*(subsetG M ({2}:Finset (Fin 3))) + (1/60:ℝ)*(subsetG M ({0,2}:Finset (Fin 3))) + (1/60:ℝ)*(subsetG M ({1,2}:Finset (Fin 3))) + (1/20:ℝ)*(subsetG M ({0,1,2}:Finset (Fin 3)))≤0:=by
    linear_combination (41/4080:ℝ)*row3 + (61/16320:ℝ)*row9 + (1/120:ℝ)*row10 + (23/5440:ℝ)*row13 + (239/16320:ℝ)*row16 + (1/60:ℝ)*row20 + (1/60:ℝ)*row22 + (1/60:ℝ)*row23 + (1/60:ℝ)*row26 + (7/680:ℝ)*row27 + (13/2040:ℝ)*row28 + (61/4080:ℝ)*row29 + (7/4080:ℝ)*row30 + (1/20:ℝ)*row31
  have E:(univ:Finset (Fin 3))=({0,1,2}:Finset (Fin 3)):=by decide
  rw [congrArg (fun T=>M.RB T) E,congrArg (fun T=>M.HB T) E]
  have EE:=e7
  have DD:=d7
  unfold subsetE base at EE
  unfold subsetD at DD
  rw [show ({0,1,2}:Finset (Fin 3)).card=3 by decide] at EE DD
  norm_num at EE DD
  linarith only [EE,DD,cert]


variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_3_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=3)
    (active:∀ i∈S,B≤F (c i)):
    131*M.RB S≤136*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 3 S card
  have vu:(univ:Finset (Fin 3)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 3)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 3, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=exact_active_3_sorted Q hF muB vb va sort
  change 131*M.RB (univ.map v)≤136*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_3_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (card:(activeSet F B c S).card=3):
    131*M.RB S≤136*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=active_3_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) card
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_3_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=3 → 131*revealedOrder G≤136*hiddenOrder G:=by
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
  have H:=active_3_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl card
  change 131*revTest G id (insert b (insert x U))≤136*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  rw [E] at H
  change 131*revealedOrder G≤136*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms active_3_exact_bound
#print axioms active_3_pruned_bound
#print axioms actual_integrable_3_active

#print axioms exact_active_3_sorted
end
end HeterogeneousSure
end OrderValue
